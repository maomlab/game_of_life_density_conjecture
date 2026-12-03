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


def _scripted_time_left(monkeypatch, answers):
    """Make units._time_left return the given answers in turn (then None: no limit)."""
    it = iter(answers)
    monkeypatch.setattr(units, "_time_left", lambda params, log=None: next(it, None))


def test_a_chained_resubmission_keeps_finished_rows(tmp_path, monkeypatch):
    unit = {"id": "t-chain", "kind": "thin-lp", "params": {"heights": [4, 5], "sector": "A2"}}
    _scripted_time_left(monkeypatch, [None, 0])        # 3x4 solves, then the job's time is used up
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    assert res["ok"] and not res["complete"]
    assert [r.get("status") for r in res["outcome"]["rows"]] == ["Optimal", "NotStarted"]
    assert units.summarize(res).startswith("INCOMPLETE")
    monkeypatch.undo()
    res = units.run_unit(unit, tmp_path / "run", echo=False)      # the next job of the chain
    assert res["complete"] and res["earlier_runs"] == 1
    assert abs(res["outcome"]["rows"][1]["value"] - 101 / 199) < 1e-8
    assert "3x4: finished in an earlier run of this unit; kept" in (tmp_path / "run" / "log.txt").read_text()
    assert units.check_manifest(tmp_path / "run") == []
    log_before = (tmp_path / "run" / "log.txt").read_text()
    again = units.run_unit(unit, tmp_path / "run", echo=False)    # a leftover job: nothing to do
    assert again == json.loads((tmp_path / "run" / "result.json").read_text())
    assert (tmp_path / "run" / "log.txt").read_text() == log_before
    assert units.check_manifest(tmp_path / "run") == []


def test_a_job_killed_in_a_later_height_keeps_the_finished_ones(tmp_path, monkeypatch):
    """result.json is written after each height, so a kill (here SystemExit while building 3x5)
    does not lose 3x4 (2026-12-03, the A3g1 unit)."""
    from gol_density.thin import lp as L
    unit = {"id": "t-kill", "kind": "thin-lp", "params": {"heights": [4, 5], "sector": "A2"}}
    build = L.build_lp

    def killed_at_5(width, k, *a, **kw):
        if k == 5:
            raise SystemExit("killed by the batch system")
        return build(width, k, *a, **kw)
    monkeypatch.setattr(L, "build_lp", killed_at_5)
    with pytest.raises(SystemExit):
        units.run_unit(unit, tmp_path / "run", echo=False)
    rec = json.loads((tmp_path / "run" / "result.json").read_text())
    assert rec["partial"] and not rec["complete"] and [r["height"] for r in rec["outcome"]["rows"]] == [4]
    assert units.check_manifest(tmp_path / "run")                 # not ingestible
    monkeypatch.undo()
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    assert res["complete"] and "3x4: finished in an earlier run of this unit; kept" in \
        (tmp_path / "run" / "log.txt").read_text()
    assert abs(res["outcome"]["rows"][1]["value"] - 101 / 199) < 1e-8
    assert units.check_manifest(tmp_path / "run") == []


def test_an_uncached_lp_is_not_built_late_in_a_job(tmp_path, monkeypatch):
    import time
    unit = {"id": "t-late", "kind": "thin-lp", "params": {"heights": [4, 5], "sector": "A2"}}
    monkeypatch.setenv("GOL_DENSITY_DEADLINE", str(int(time.time()) + 1000))
    # 3x4: most of the job left, built and solved; 3x5: 100 s left, not built
    _scripted_time_left(monkeypatch, [1000, None, 100])
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    assert res["ok"] and not res["complete"]
    assert [r.get("status") for r in res["outcome"]["rows"]] == ["Optimal", "NotStarted"]
    assert "built at the start of the next job" in (tmp_path / "run" / "log.txt").read_text()


def test_exact_refinement_is_resumed_after_a_deadline(tmp_path, monkeypatch):
    unit = {"id": "t-exact", "kind": "thin-lp",
            "params": {"heights": [5], "sector": "A2", "exact": "vertex", "save_certificate": True}}
    _scripted_time_left(monkeypatch, [None, 1, 1, 1, 0])     # the solve, three rounds, then the deadline
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    row = res["outcome"]["rows"][0]
    assert not res["complete"] and row["exact"]["interrupted"] and row["exact"]["rounds"] == 3
    assert (tmp_path / "run" / "basis_3x5.npz").exists() and (tmp_path / "run" / "refine_3x5.pkl").exists()
    monkeypatch.undo()
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    row = res["outcome"]["rows"][0]
    assert res["complete"] and row["exact"]["value"] == "101/199" and row["exact"]["verified_on_all_words"]
    log = (tmp_path / "run" / "log.txt").read_text()
    assert "optimal basis loaded from basis_3x5.npz" in log and "refinement resumed" in log
    assert not (tmp_path / "run" / "refine_3x5.pkl").exists()


def test_sat_cubes_unit_tight_sets_and_rotors(tmp_path):
    """gap 0: a tight set fits in a 3 x 3 box (a block); with rotor, none that contains a rotor does."""
    base = {"problem": "hb-box", "size": 3, "margin": 1, "workers": 2, "gap": 0}
    r = units.run_unit({"id": "t-tight", "kind": "sat-cubes", "params": base}, tmp_path / "t", echo=False)
    assert r["ok"] and r["outcome"]["sat_cube"] is not None
    r = units.run_unit({"id": "t-rot", "kind": "sat-cubes", "params": dict(base, rotor=True)}, tmp_path / "r",
                       echo=False)
    assert r["ok"] and r["outcome"]["unsat"]
    import os
    import hb_violator_sat as H                    # search/ is on the path after the unit ran
    assert "ROTOR" not in os.environ and H.GAP == int(os.environ.get("GAP", 1))   # nothing leaks


def test_sat_cubes_unit_box_and_resume(tmp_path):
    """The sat-cubes unit: an HB box search (no violator in a 4 x 4 box), complete; a rerun keeps
    the finished cubes; and the excess question for a 3 x 3 box (excess 3 is reached, 4 is not)."""
    unit = {"id": "t-sat", "kind": "sat-cubes",
            "params": {"problem": "hb-box", "size": 4, "margin": 2, "workers": 2}}
    r = units.run_unit(unit, tmp_path / "a", echo=False)
    assert r["ok"] and r["complete"] and r["outcome"]["unsat"] and r["outcome"]["sat_cube"] is None
    assert len(r["outcome"]["done"]) == r["outcome"]["cubes"]
    for t, sat in ((3, True), (4, False)):
        u = {"id": f"t-ex{t}", "kind": "sat-cubes",
             "params": {"problem": "excess", "size": 3, "margin": 1, "target": t, "workers": 2}}
        o = units.run_unit(u, tmp_path / f"e{t}", echo=False)["outcome"]
        assert (o["sat_cube"] is not None) == sat


def test_sat_cubes_unit_qlocal(tmp_path):
    """sat-cubes with qlocal: no HB violator in a 4 x 4 box even with the rule only on Q; the
    environment switch does not leak into a later ordinary run."""
    import os
    unit = {"id": "t-ql", "kind": "sat-cubes", "params": {"problem": "hb-box", "size": 4, "qlocal": True, "workers": 2}}
    o = units.run_unit(unit, tmp_path / "q", echo=False)["outcome"]
    assert o["unsat"] and o["qlocal"] and o["margin"] == 0
    unit2 = {"id": "t-nq", "kind": "sat-cubes", "params": {"problem": "hb-box", "size": 3, "margin": 1, "workers": 2}}
    o2 = units.run_unit(unit2, tmp_path / "n", echo=False)["outcome"]
    assert o2["unsat"] and not o2["qlocal"] and "QLIFE" not in os.environ


def test_sat_cubes_unit_list_of_tori(tmp_path):
    """sat-cubes with a list of twisted tori: no HB violator on 4x4 and on 3x5 with shear 1."""
    unit = {"id": "t-tori", "kind": "sat-cubes",
            "params": {"problem": "hb-torus", "sizes": ["4x4+0", "3x5+1"], "workers": 2}}
    r = units.run_unit(unit, tmp_path, echo=False)
    assert r["ok"] and r["complete"] and r["outcome"]["unsat"] and len(r["outcome"]["runs"]) == 2
