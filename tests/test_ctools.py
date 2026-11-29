"""The C tools through their wrappers (need `make -C csrc`)."""
import pytest

from gol_density import ctools

pytestmark = pytest.mark.ctools


@pytest.mark.parametrize("p,codes", [(4, 98), (5, 532)])
def test_vertical_periods(tmp_path, p, codes):
    r = ctools.vperiod_closure(p, "A3", tmp_path, threads=2)
    assert r.density_le_half and r.new_classes == []
    assert r.codes_on_cycles == codes
    assert r.max_potential == p          # the heaviest slab excess is one cell per row


@pytest.mark.parametrize("ab,core,codes", [((3, 1), 432, 33), ((5, 2), 41604, 226)])
def test_families(tmp_path, ab, core, codes):
    r = ctools.family_closure(*ab, "A3", tmp_path, threads=2)
    assert r.density_le_half and r.new_classes == []
    assert r.core_states == core and r.codes_on_cycles == codes


def test_an_incomplete_allowed_set_is_detected(tmp_path):
    """Remove one class that occurs on density-1/2 cycles of family (3,1) from the allowed set: the
    closure test must report exactly that class."""
    import numpy as np

    from gol_density import allowed, pairwin

    full = allowed.allowed_table("A3")
    ctools.family_closure(3, 1, full, tmp_path / "a", threads=2)
    on = np.flatnonzero(np.fromfile(tmp_path / "a" / "win_3_1.bin", dtype=np.uint8))
    cls = int(pairwin.canon_table()[on].max())            # some class on the cycles
    reduced = full.copy()
    reduced[pairwin.class_members([cls])] = False
    r = ctools.family_closure(3, 1, reduced, tmp_path / "b", threads=2)
    assert r.density_le_half and r.new_classes == [f"{cls:#07x}"]


@pytest.mark.slow
def test_vertical_period_8_finds_the_31_classes_of_a1(tmp_path):
    r = ctools.vperiod_closure(8, "base", tmp_path, threads=8, symmetric=False)
    assert r.density_le_half and len(r.new_classes) == 31 and r.max_potential == 8
    r1 = ctools.vperiod_closure(8, "A1", tmp_path, threads=8, symmetric=False)
    assert r1.new_classes == []


def test_more_threads_than_the_old_static_limit(tmp_path):
    # the tools had per-thread arrays of size 64; the cluster units asked for 96 (segfault in
    # fam_core_fast, stack smashing in vper_sym, 2026-11-15).  Same results at any thread count.
    ref = ctools.family_closure(5, 2, "A3", tmp_path / "f2", threads=2)
    for th in (96, 1000):
        r = ctools.family_closure(5, 2, "A3", tmp_path / f"f{th}", threads=th)
        assert (r.core_states, r.codes_on_cycles, r.new_classes) == \
               (ref.core_states, ref.codes_on_cycles, ref.new_classes)
    v = ctools.vperiod_closure(6, "A3", tmp_path / "v", threads=96, symmetric=True, hashbits=22)
    w = ctools.vperiod_closure(6, "A3", tmp_path / "w", threads=96, symmetric=False)
    assert v.density_le_half and w.density_le_half and v.codes_on_cycles == w.codes_on_cycles


@pytest.mark.parametrize("stop", ["tasks:20000", "sweep:3"])
def test_the_core_tool_resumes_after_a_deadline(tmp_path, monkeypatch, stop):
    ref = ctools.family_closure(7, 1, "A3", tmp_path / "ref", threads=2)
    monkeypatch.setenv("GOL_DENSITY_TEST_STOP", stop)            # stop as if the job's time were up
    with pytest.raises(ctools.ToolInterrupted):
        ctools.family_closure(7, 1, "A3", tmp_path / "run", threads=2)
    assert (tmp_path / "run" / "fam_core_7_1.u64.ckpt").exists()
    assert not (tmp_path / "run" / "fam_core_7_1.u64").exists()
    monkeypatch.delenv("GOL_DENSITY_TEST_STOP")
    r = ctools.family_closure(7, 1, "A3", tmp_path / "run", threads=2)
    assert (tmp_path / "run" / "fam_core_7_1.u64").read_bytes() == (tmp_path / "ref" / "fam_core_7_1.u64").read_bytes()
    assert (r.core_states, r.codes_on_cycles, r.new_classes) == (ref.core_states, ref.codes_on_cycles, ref.new_classes)
    assert not (tmp_path / "run" / "fam_core_7_1.u64.ckpt").exists()


@pytest.mark.parametrize("stop", ["pass:2", "converged:1"])
def test_vper_sym_resumes_after_a_deadline(tmp_path, monkeypatch, stop):
    ref = ctools.vperiod_closure(6, "A3", tmp_path / "ref", threads=2, symmetric=True)
    monkeypatch.setenv("GOL_DENSITY_TEST_STOP", stop)
    with pytest.raises(ctools.ToolInterrupted):
        ctools.vperiod_closure(6, "A3", tmp_path / "run", threads=2, symmetric=True)
    monkeypatch.delenv("GOL_DENSITY_TEST_STOP")
    r = ctools.vperiod_closure(6, "A3", tmp_path / "run", threads=2, symmetric=True)
    assert (r.density_le_half, r.codes_on_cycles, r.max_potential) == (ref.density_le_half, ref.codes_on_cycles,
                                                                       ref.max_potential)
    assert (tmp_path / "run" / "vper_6" / "cyc_windows.bin").read_bytes() == \
        (tmp_path / "ref" / "vper_6" / "cyc_windows.bin").read_bytes()
    assert not (tmp_path / "run" / "vper_6" / "vper_sym.ckpt").exists()


def test_an_interrupted_closure_unit_is_incomplete_and_resumes(tmp_path, monkeypatch):
    from gol_density import units

    unit = {"id": "t-fam", "kind": "family-closure", "params": {"families": [[5, 2], [7, 1]], "threads": 2}}
    monkeypatch.setenv("GOL_DENSITY_TEST_STOP", "sweep:50")      # (5,2) needs 37 sweeps, (7,1) 67
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    assert res["ok"] and not res["complete"]
    assert [c.get("interrupted", False) for c in res["outcome"]["closures"]] == [False, True]
    assert units.summarize(res).startswith("INCOMPLETE")
    monkeypatch.delenv("GOL_DENSITY_TEST_STOP")
    res = units.run_unit(unit, tmp_path / "run", echo=False)
    assert res["complete"] and res["outcome"]["all_density_le_half"]
    assert [c["core_states"] for c in res["outcome"]["closures"]] == [41604, 239671]
    assert "family (5,2): finished in an earlier run of this unit; kept" in (tmp_path / "run" / "log.txt").read_text()


@pytest.mark.parametrize("ab", [(3, 1), (4, 1), (5, 2), (6, 1)])
@pytest.mark.parametrize("adjacency", ["king", "orth"])
def test_hall_fam_agrees_with_the_python_test(tmp_path, ab, adjacency):
    import numpy as np

    from gol_density import hall

    a, b = ab
    ctools.family_closure(a, b, "A3", tmp_path, threads=2, keep_core=True, save_cycles=False)
    core = tmp_path / f"fam_core_{a}_{b}.u64"
    c = ctools.hall_family(a, b, core, tmp_path, threads=2, adjacency=adjacency)
    p = hall.family_hall_test(a, b, core=hall.core_from_states(a, b, np.fromfile(core, dtype=np.uint64).astype(np.int64)),
                              adjacency=adjacency)
    assert (c["labelled_states"], c["labelled_edges"], c["holds"], c["diverged"]) == \
        (p.labelled_states, p.labelled_edges, p.holds, p.diverged)
    if p.holds:                       # after a divergence the potentials only say "large"
        assert (c["max_deficiency"], c["max_lead"]) == (p.max_deficiency, p.max_lead)
    assert c["holds"] == (adjacency == "king")      # edge neighbours alone fail in these families


def test_hall_fam_resumes_after_a_deadline(tmp_path, monkeypatch):
    ctools.family_closure(7, 1, "A3", tmp_path, threads=2, keep_core=True, save_cycles=False)
    core = tmp_path / "fam_core_7_1.u64"
    ref = ctools.hall_family(7, 1, core, tmp_path, threads=2)
    monkeypatch.setenv("GOL_DENSITY_TEST_STOP", "pass:7")
    with pytest.raises(ctools.ToolInterrupted):
        ctools.hall_family(7, 1, core, tmp_path, threads=2)
    assert (tmp_path / "fam_core_7_1.u64.hall_king.ckpt").exists()
    monkeypatch.delenv("GOL_DENSITY_TEST_STOP")
    r = ctools.hall_family(7, 1, core, tmp_path, threads=2)
    assert {k: r[k] for k in ("labelled_states", "labelled_edges", "holds", "max_deficiency", "max_lead")} == \
        {k: ref[k] for k in ("labelled_states", "labelled_edges", "holds", "max_deficiency", "max_lead")}
    assert r["holds"] and r["max_lead"] == 2
    assert not (tmp_path / "fam_core_7_1.u64.hall_king.ckpt").exists()


def test_hb_vper_small_periods_and_control():
    """csrc/hb_vper: HB holds for every configuration of vertical period 4 (as in
    search/hb_vperiod.py); the false inequality with constant 1/4 is detected."""
    import subprocess
    exe = ctools.find_tool("hb_vper")
    ok = subprocess.run([exe, "4"], capture_output=True, text=True)
    assert ok.returncode == 0 and "2181 on bi-infinite walks" in ok.stdout and "HOLDS" in ok.stdout
    bad = subprocess.run([exe, "3", "200", "4"], capture_output=True, text=True)
    assert bad.returncode == 2 and "FAILS" in bad.stdout


def test_hb_vper2_matches_hb_vper():
    """csrc/hb_vper2 (sparse, source-driven): same words, keys and reached pairs as hb_vper at
    vertical period 5; HB holds; the constant-1/4 control finds a positive walk."""
    import re
    import subprocess
    exe = ctools.find_tool("hb_vper2")
    ok = subprocess.run([exe, "5"], capture_output=True, text=True)
    assert ok.returncode == 0 and "27347 on bi-infinite walks, 12637 keys" in ok.stdout
    assert "959141 reached pairs" in ok.stdout and "HOLDS" in ok.stdout
    bad = subprocess.run([exe, "3", "20", "4"], capture_output=True, text=True)
    best = int(re.search(r"best empty-to-empty weight (-?\d+)", bad.stdout).group(1))
    assert bad.returncode == 2 and best > 0


def test_hb_strip_width_one_and_control():
    """csrc/hb_strip: HB holds for every finite set inside a strip of width 1 (Life on one more
    column each side); with constant 1/4 an empty-to-empty walk of positive weight appears."""
    import re
    import subprocess
    exe = ctools.find_tool("hb_strip")
    ok = subprocess.run([exe, "1", "1", "50"], capture_output=True, text=True)
    assert ok.returncode == 0 and "6596118 on bi-infinite walks" in ok.stdout and "HOLDS" in ok.stdout
    bad = subprocess.run([exe, "1", "1", "10", "4"], capture_output=True, text=True)
    best = int(re.search(r"best empty-to-empty weight (-?\d+)", bad.stdout).group(1))
    assert bad.returncode == 2 and best > 0
