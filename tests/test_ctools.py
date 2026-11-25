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
