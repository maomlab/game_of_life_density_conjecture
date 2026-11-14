"""Allowed sets and the witnesses that forced each enlargement."""
import numpy as np
import pytest

from gol_density import allowed, pairwin, witnesses

EXPECTED = {"base": (1191, 122), "A1": (1601, 153), "A2": (1681, 158), "A3": (1713, 161)}


@pytest.mark.parametrize("name", allowed.NAMES)
def test_counts_and_closure(name):
    ok = allowed.allowed_table(name)
    assert (int(ok.sum()), len(pairwin.classes(ok))) == EXPECTED[name]
    assert (ok <= pairwin.admissible_table()).all()
    idx = np.flatnonzero(ok)
    for g in pairwin.symmetries():
        assert ok[pairwin._permute(idx, g)].all()
    assert ok[pairwin.rot90_table()[idx]].all()        # needed by the rotation coupling


def test_nested():
    tabs = [allowed.allowed_table(n) for n in allowed.NAMES]
    for small, big in zip(tabs, tabs[1:]):
        assert (small <= big).all() and big.sum() > small.sum()


def test_static_and_complementary_windows_are_allowed():
    codes = np.arange(pairwin.NCODES)
    adm = pairwin.admissible_table()
    base = allowed.allowed_table("base")
    assert base[(pairwin.is_static(codes) | pairwin.is_complementary(codes)) & adm].all()


def test_extra_classes():
    ok = allowed.allowed_table("A2", [0x15aa, 0x391c, 0x8af5])
    assert (ok == allowed.allowed_table("A3")).all()
    assert allowed.parse_classes("0x15aa, 0x391c") == [0x15aa, 0x391c]


def test_witnesses_are_density_half_oscillators():
    reps = witnesses.check_all()
    assert set(reps) == {"torus_8x14", "family_7_4_period_176", "family_10_1_period_144"}
    for rep in reps.values():
        assert rep["ok"] and rep["outside"]["A3"] == []


def test_each_witness_forces_its_enlargement():
    reps = witnesses.check_all()
    # 8 x 14 torus: 9 classes outside the base set, none outside A1
    assert len(reps["torus_8x14"]["outside"]["base"]) == 9 and reps["torus_8x14"]["outside"]["A1"] == []
    # (7,4), period 176: exactly the five classes that define A2
    assert reps["family_7_4_period_176"]["outside"]["A1"] == ["0x026b0", "0x0527c", "0x08dd3", "0x0cfe9", "0x28fcf"]
    assert reps["family_7_4_period_176"]["outside"]["A2"] == []
    # (10,1), period 144: exactly the three classes that define A3
    assert reps["family_10_1_period_144"]["outside"]["A2"] == ["0x015aa", "0x0391c", "0x08af5"]
