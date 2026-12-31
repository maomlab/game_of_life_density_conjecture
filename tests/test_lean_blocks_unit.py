"""The lean-blocks unit: slices in shuffled order still build every block once, and a resubmission skips what is done (2026-12-26)."""
import json
import os
import stat

from gol_density import units as U


def fake_lake(tmp_path, monkeypatch):
    """A `lake` that only notes what it is asked to build."""
    b = tmp_path / "bin"
    b.mkdir()
    f = b / "lake"
    f.write_text(f"#!/bin/bash\necho \"$2\" >> {tmp_path}/built.txt\n")
    f.chmod(f.stat().st_mode | stat.S_IEXEC)
    monkeypatch.setenv("PATH", f"{b}:{os.environ['PATH']}")
    return lambda: (tmp_path / "built.txt").read_text().split() if (tmp_path / "built.txt").exists() else []


def test_shuffled_slices_cover_every_block_once(tmp_path, monkeypatch):
    built = fake_lake(tmp_path, monkeypatch)
    blocks = [f"GolDensity.X{i}" for i in range(50)]
    (tmp_path / "m.json").write_text(json.dumps({"shards": ["GolDensity.D"], "pre": ["GolDensity.P"], "blocks": blocks, "tops": ["GolDensity.T"], "axioms": ["t"]}))
    monkeypatch.setattr(U, "_repo_root", lambda params: tmp_path)
    orders = []
    for i in range(3):
        n0 = len(built())
        out = tmp_path / f"o{i}"
        out.mkdir()
        r = U.unit_lean_blocks(dict(manifest="m.json", omit=["shards", "pre", "tops", "axioms"], blocks_slice=[i, 3], shuffle=1, jobs=1), out, lambda m: None)
        assert r["all_ok"] and r["blocks_ok"]
        got = built()[n0:]
        assert sorted(got) == sorted(blocks[i::3]) and got != blocks[i::3]
        orders += got
    assert sorted(orders) == sorted(blocks)


def test_resubmission_skips_finished_blocks(tmp_path, monkeypatch):
    built = fake_lake(tmp_path, monkeypatch)
    monkeypatch.setattr(U, "_repo_root", lambda params: tmp_path)
    p = dict(blocks=[f"GolDensity.X{i}" for i in range(12)], shuffle=1, jobs=2)
    done = [{"module": f"GolDensity.X{i}", "ok": True, "seconds": 1, "peak_gb": 1.0} for i in range(7)]
    r = U.unit_lean_blocks({**p, "_previous": {"modules": done}}, tmp_path, lambda m: None)
    assert r["all_ok"] and sorted(built()) == sorted(f"GolDensity.X{i}" for i in range(7, 12))


def test_a_slice_builds_the_modules_under_its_blocks_once_and_first(tmp_path, monkeypatch):
    """298a-d (2026-12-29): twenty lake processes built the same library modules at once, and blocks failed."""
    built = fake_lake(tmp_path, monkeypatch)
    blocks = [f"GolDensity.X{i}" for i in range(9)]
    (tmp_path / "m.json").write_text(json.dumps({"pre": ["GolDensity.P"], "blocks": blocks}))
    monkeypatch.setattr(U, "_repo_root", lambda params: tmp_path)
    p = dict(manifest="m.json", omit=["pre"], jobs=4)
    r = U.unit_lean_blocks(p, tmp_path, lambda m: None)
    assert r["all_ok"] and built()[0] == "GolDensity.P" and sorted(built()[1:]) == blocks
    assert [m["module"] for m in r["modules"] if m["module"] not in blocks] == []          # not one of the slice's own results
    n = len(built())
    assert U.unit_lean_blocks({**p, "_previous": r}, tmp_path, lambda m: None)["all_ok"] and len(built()) == n      # nothing left, nothing built


def test_a_resumed_job_builds_the_modules_under_its_blocks_once_and_first(tmp_path, monkeypatch):
    """Unit 303 (2026-12-30): `pre` is recorded as built, but the library under it is not in the resumed job's new local copy."""
    built = fake_lake(tmp_path, monkeypatch)
    blocks = [f"GolDensity.X{i}" for i in range(9)]
    (tmp_path / "m.json").write_text(json.dumps({"pre": ["GolDensity.P"], "blocks": blocks}))
    monkeypatch.setattr(U, "_repo_root", lambda params: tmp_path)
    p = dict(manifest="m.json", jobs=4)
    done = [{"module": m, "ok": True, "seconds": 1, "peak_gb": 1.0} for m in ["GolDensity.P"] + blocks[:3]]
    assert U.unit_lean_blocks({**p, "_previous": {"modules": done}}, tmp_path, lambda m: None)["all_ok"]
    assert built()[0] == "GolDensity.P" and sorted(built()[1:]) == blocks[3:]
    (tmp_path / "built.txt").unlink()
    assert U.unit_lean_blocks(p, tmp_path, lambda m: None)["all_ok"]                       # a first job: `pre` once, not twice
    assert built()[0] == "GolDensity.P" and sorted(built()[1:]) == blocks


def test_a_failed_module_is_tried_once_more_and_the_shards_wait_for_what_they_import(tmp_path, monkeypatch):
    """The first job of unit 303 (2026-12-30): 21 data shards failed when 20 lake processes started at once in a new copy."""
    built = fake_lake(tmp_path, monkeypatch)
    lake = tmp_path / "bin" / "lake"
    lake.write_text(f"#!/bin/bash\necho \"$2\" >> {tmp_path}/built.txt\n[ $2 = GolDensity.X1 ] && [ $(grep -c '^GolDensity.X1$' {tmp_path}/built.txt) = 1 ] && {{ echo first; exit 1; }}\n[ $2 = GolDensity.X2 ] && exit 1\nexit 0\n")
    (tmp_path / "GolDensity").mkdir()
    for i in range(4):
        (tmp_path / "GolDensity" / f"X{i}.lean").write_text("import GolDensity.Under\n\nnamespace X\n")
    monkeypatch.setattr(U, "_repo_root", lambda params: tmp_path)
    r = U.unit_lean_blocks(dict(shards=[f"GolDensity.X{i}" for i in range(4)], blocks=["GolDensity.B"], jobs=4), tmp_path, lambda m: None)
    b = built()
    assert b[0] == "GolDensity.Under" and b.count("GolDensity.Under") == 1
    assert [b.count(f"GolDensity.X{i}") for i in range(4)] == [1, 2, 2, 1]                   # not a third time
    ok = {m["module"]: m["ok"] for m in r["modules"]}
    assert ok["GolDensity.X1"] and not ok["GolDensity.X2"] and r["failed"] == "GolDensity.X2" and "GolDensity.B" not in b
    assert len(list((tmp_path / "lake").glob("GolDensity.X1.failed-*.log"))) == 1            # the reason is kept


def test_a_job_writes_its_blocks_itself_and_deletes_them(tmp_path, monkeypatch):
    """Roadmap L.7 (2026-12-31): the blocks with the rows of a large certificate are never stored; `tops` go to lean itself, lake would ask for their sources."""
    fake_lake(tmp_path, monkeypatch)
    lib, here = tmp_path / ".lake/build/lib/lean/GolDensity", tmp_path / "GolDensity"
    lib.mkdir(parents=True)
    here.mkdir()
    (tmp_path / "bin" / "lake").write_text(f"""#!/bin/bash
echo "$*" >> {tmp_path}/calls.txt
if [ $1 = env ]; then exit 0; fi
f=$(echo $2 | tr . /); [ -e $f.lean ] || {{ echo "no source $2"; exit 1; }}
cat $f.lean >> {tmp_path}/seen.txt; touch .lake/build/lib/lean/$f.olean
""")
    (tmp_path / "write.sh").write_text("[ $2 = 3 ] && [ -e stop ] && exit 1\necho \"rows $2 to $3\" > $1/XV$2.lean; echo data > $1/XV$2.bin\n")
    (here / "P.lean").write_text("namespace X\n")
    (here / "XS0.lean").write_text("import GolDensity.P\n\nnamespace X\n")
    (here / "XV1.lean").write_text("mine\n")                                                # a source that is there is neither written nor deleted
    (here / "XFinal.lean").write_text("import GolDensity.XS0\n" + "".join(f"import GolDensity.XV{i}\n" for i in range(5)) + "\nnamespace X\n")
    blocks = ["GolDensity.XS0"] + [f"GolDensity.XV{i}" for i in range(5)]
    (tmp_path / "m.json").write_text(json.dumps({"pre": ["GolDensity.P"], "blocks": blocks, "tops": ["GolDensity.XFinal"],
                                                 "make": {"prefix": "GolDensity.XV", "command": ["bash", "write.sh", "{dir}", "{i}", "{j}"]}}))
    monkeypatch.setattr(U, "_repo_root", lambda params: tmp_path)
    (tmp_path / "stop").touch()
    r = U.unit_lean_blocks(dict(manifest="m.json", jobs=2), tmp_path, lambda m: None)
    assert not r["all_ok"] and [m["module"] for m in r["modules"] if not m["ok"]] == ["GolDensity.XV3"]
    assert "the source was not written" in (tmp_path / "lake" / "GolDensity.XV3.log").read_text()
    (tmp_path / "stop").unlink()
    r = U.unit_lean_blocks(dict(manifest="m.json", jobs=2, _previous=r), tmp_path, lambda m: None)
    assert r["all_ok"] and sorted(f.name for f in here.iterdir()) == ["P.lean", "XFinal.lean", "XS0.lean", "XV1.lean"]
    seen = (tmp_path / "seen.txt").read_text()
    assert [seen.count(f"rows {i} to {i + 1}\n") for i in range(5)] == [1, 0, 1, 1, 1] and seen.count("mine") == 1
    assert (tmp_path / "calls.txt").read_text().splitlines()[-1].startswith("env lean ") and "build GolDensity.XFinal" not in (tmp_path / "calls.txt").read_text()


def test_the_local_copy_takes_what_is_built_of_blocks_without_sources(tmp_path):
    lib, here = tmp_path / ".lake/build/lib/lean/GolDensity", tmp_path / "GolDensity"
    lib.mkdir(parents=True)
    here.mkdir()
    (tmp_path / ".lake" / "packages").mkdir()
    for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        (tmp_path / f).touch()
    (here / "XFinal.lean").write_text("import GolDensity.XV0\nimport GolDensity.XV1\nimport GolDensity.XD0\n\nnamespace X\n")
    (here / "XD0.lean").write_text("namespace X\nload_nats \"XD0.bin\"\n")
    (here / "XD0.bin").write_text("numbers")                                               # goes with its source
    (lib / "XV0.olean").write_text("0")
    made = {"GolDensity.XV0", "GolDensity.XV1"}
    loc = U._lean_local_copy(tmp_path, ["GolDensity.XFinal", *made], lambda m: None, made)
    got = sorted(str(f.relative_to(loc)) for f in loc.rglob("*X*"))
    import shutil
    shutil.rmtree(loc)
    assert got == [".lake/build/lib/lean/GolDensity/XV0.olean", "GolDensity/XD0.bin", "GolDensity/XD0.lean", "GolDensity/XFinal.lean"]
