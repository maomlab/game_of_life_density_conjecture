"""Work units: run, manifest, ingest."""
import json

import pytest

from gol_density import units

UNIT = {"id": "t-thin", "kind": "thin-lp", "why": "test",
        "params": {"heights": [4], "sector": "A2", "exact": "vertex", "save_certificate": True}}


def test_run_and_ingest(tmp_path):
    res = units.run_unit(UNIT, tmp_path / "run", echo=False)
    assert res["ok"]
    row = res["outcome"]["rows"][0]
    assert row["exact"]["value"] == "21/41" and row["exact"]["verified_on_all_words"]
    assert abs(row["bound"] - 21 / 41) < 1e-8
    assert res["provenance"]["package"] and "time_utc" in res["provenance"]
    assert units.check_manifest(tmp_path / "run") == []
    out = units.ingest(tmp_path / "run", tmp_path / "results")
    assert (tmp_path / "results" / "t-thin" / "result.json").exists()
    line = json.loads((tmp_path / "results" / "index.jsonl").read_text().splitlines()[-1])
    assert line["id"] == "t-thin" and "21/41" in line["summary"]
    assert "exact 21/41" in units.summarize(out)


def test_slurm_log_may_grow_after_the_manifest(tmp_path):
    # the job script appends to slurm-<job>.out after the unit has written its manifest
    (tmp_path / "run").mkdir()
    (tmp_path / "run" / "slurm-1.out").write_text("host x\n")
    units.run_unit(UNIT, tmp_path / "run", echo=False)
    assert "slurm-1.out" not in (tmp_path / "run" / "MANIFEST.sha256").read_text()
    with open(tmp_path / "run" / "slurm-1.out", "a") as f:
        f.write("finished\n")
    assert units.check_manifest(tmp_path / "run") == []
    units.ingest(tmp_path / "run", tmp_path / "results")
    assert (tmp_path / "results" / "t-thin" / "slurm-1.out").read_text().endswith("finished\n")


def test_tampered_or_unfinished_runs_are_refused(tmp_path):
    units.run_unit(UNIT, tmp_path / "run", echo=False)
    (tmp_path / "run" / "result.json").write_text("{}")
    assert any("checksum" in p for p in units.check_manifest(tmp_path / "run"))
    with pytest.raises(RuntimeError):
        units.ingest(tmp_path / "run", tmp_path / "results")
    (tmp_path / "run" / "MANIFEST.sha256").unlink()
    assert "did not finish" in units.check_manifest(tmp_path / "run")[0]


def test_a_failing_unit_is_recorded_not_raised(tmp_path):
    res = units.run_unit({"id": "bad", "kind": "thin-lp", "params": {"heights": [4], "sector": "nonsense"}},
                         tmp_path / "bad", echo=False)
    assert not res["ok"] and "KeyError" in res["error"]
    assert units.check_manifest(tmp_path / "bad") == []
    assert units.summarize(res).startswith("FAILED")


def test_unknown_kind():
    with pytest.raises(KeyError):
        units.run_unit({"id": "x", "kind": "nope"})


def test_lp_cache_and_build_only(tmp_path):
    """A build-only unit stores the LP; a second unit solves from the stored file."""
    base = {"heights": [5], "sector": "A2", "lp_cache": str(tmp_path / "cache")}
    r1 = units.run_unit({"id": "b", "kind": "thin-lp", "params": dict(base, solver="none")}, tmp_path / "b", echo=False)
    assert r1["ok"] and r1["outcome"]["rows"][0]["words"] == 26920
    assert "enumerated" in units.summarize(r1)
    r2 = units.run_unit({"id": "s", "kind": "thin-lp", "params": dict(base, solver="ipm")}, tmp_path / "s", echo=False)
    assert abs(r2["outcome"]["rows"][0]["value"] - 101 / 199) < 1e-8
    assert "loaded" in (tmp_path / "s" / "log.txt").read_text()


def test_selftest_unit(tmp_path):
    res = units.run_unit({"id": "st", "kind": "selftest", "params": {}}, tmp_path / "st", echo=False)
    assert res["ok"], res.get("error")
    assert abs(res["outcome"]["reference"] - 39 / 77) < 1e-8


def test_a_deadline_stops_the_solver_and_a_resubmission_resumes(tmp_path, monkeypatch):
    pytest.importorskip("torch")
    import time
    unit = {"id": "t-pdhg", "kind": "thin-lp", "resources": {"hours": 1},
            "params": {"heights": [5], "sector": "A2", "solver": "pdhg", "devices": "cpu", "tol": -1,
                       "deadline_reserve": 0, "min_solve_seconds": 0, "checkpoint_every": 0, "log_every": 0}}
    # a job that ends 10 s from now, with a tolerance that is never met: the solver stops at the deadline,
    # with a valid bound and a checkpoint
    monkeypatch.setenv("GOL_DENSITY_DEADLINE", str(int(time.time()) + 10))
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    row = res["outcome"]["rows"][0]
    assert res["ok"] and row["status"] == "TimeLimit"
    assert row["bound"] >= 101 / 199 - 1e-9                       # an upper bound whatever the iterate
    assert (tmp_path / "run" / "ckpt_3x5.npz").exists()
    assert "TimeLimit" in units.summarize(res)
    # resubmitted without a deadline: resumes from the checkpoint, converges, removes it
    monkeypatch.delenv("GOL_DENSITY_DEADLINE")
    unit["params"]["tol"] = 1e-9
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    row = res["outcome"]["rows"][0]
    assert row["status"] == "Converged" and abs(row["value"] - 101 / 199) < 1e-7
    assert "resuming from ckpt_3x5.npz" in (tmp_path / "run" / "log.txt").read_text()
    assert not (tmp_path / "run" / "ckpt_3x5.npz").exists()
    assert units.check_manifest(tmp_path / "run") == []


@pytest.mark.ctools
def test_hall_family_unit(tmp_path):
    res = units.run_unit({"id": "h", "kind": "hall-family", "params": {"families": [[3, 1], [5, 2]], "threads": 2}},
                         tmp_path / "h", echo=False)
    assert res["ok"] and res["outcome"]["all_hold"]
    assert [r["core_states"] for r in res["outcome"]["families"]] == [432, 41604]
    assert units.summarize(res) == "H1 holds in (3,1), (5,2)"
