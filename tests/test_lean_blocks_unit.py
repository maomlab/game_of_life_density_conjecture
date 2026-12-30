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
