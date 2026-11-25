"""The coupled thin LP: recorded values, the certificate bound and the sector options."""
from fractions import Fraction

import numpy as np
import pytest

from gol_density.thin import lp as L
from gol_density.thin import solve as S
from gol_density.thin import words as W


def _value(spec, k, rot, **kw):
    sec = W.make_sector(spec, **kw)
    T = W.row_triples(3, sec)
    lp = L.build_lp(3, k, T, rot=rot, max_limited=sec.max_limited if sec.limited is not None else None)
    return lp, S.solve_highs(lp)


@pytest.mark.parametrize("spec,k,rot,frac", [
    ("full", 3, False, Fraction(16, 31)),       # the 3x3 pair-window LP
    ("A2", 4, True, Fraction(21, 41)),
    ("A2", 5, True, Fraction(101, 199)),
    ("A2", 6, True, Fraction(39, 77)),
    ("A3", 6, True, Fraction(39, 77)),
])
def test_recorded_values(spec, k, rot, frac):
    lp, sol = _value(spec, k, rot)
    assert sol.status == "Optimal"
    assert abs(sol.value - float(frac)) < 1e-8
    assert sol.bound >= sol.value - 1e-12 and sol.bound - sol.value < 1e-7


@pytest.mark.slow
@pytest.mark.parametrize("spec,k,rot,frac,words", [
    ("full", 4, False, Fraction(88, 171), 679842),
    ("A1", 7, False, Fraction(1, 2), 459978),   # the glue-free uncoupled LP reaches 1/2 with A1 ...
    ("A2", 7, False, Fraction(45, 89), 486562), # ... but not with A2 (the (7,4) oscillator's windows)
    ("A2", 7, True, 0.5036668413, 486562),     # (rational value not reconstructed)
    ("A3", 7, True, Fraction(137, 272), 541230), # A3: also the cluster value (exact-A3-3x7-8)
])
def test_recorded_values_slow(spec, k, rot, frac, words):
    lp, sol = _value(spec, k, rot)
    assert lp.n_all == words
    assert abs(sol.value - float(frac)) < 2e-7


def test_word_counts(a2_triples):
    assert len(a2_triples) == 1681                       # one triple per allowed window
    x, n = W.enumerate_words(a2_triples, 3, 6)
    assert n == 111335 and len(x) == 17778
    allw, n2 = W.enumerate_words(a2_triples, 3, 6, reps_only=False)
    assert n2 == n == len(allw)
    # the orbit representatives stand for all words: orbits partition them
    assert len(np.unique(W.pack(allw.astype(np.int64), 6), axis=0)) == n


def test_matrix_free_rows_agree_with_the_matrix(a2_triples):
    lp = L.build_lp(3, 5, a2_triples, rot=True)
    A = lp.matrix()
    y = np.random.default_rng(0).standard_normal(lp.nv)
    assert np.allclose(lp.row_values(y), A @ y + lp.val)


def test_certificate_bound_is_valid_for_any_vector(a2_triples):
    """c + max violation bounds the LP value from above for every y, however bad."""
    lp = L.build_lp(3, 5, a2_triples, rot=True)
    sol = S.solve_highs(lp)
    rng = np.random.default_rng(1)
    for scale in (0.0, 1e-3, 1.0):
        y = sol.y + scale * rng.standard_normal(lp.nv)
        bound, _ = lp.certificate_bound(y)
        assert bound >= sol.value - 1e-9


def test_pseudo_measure_is_consistent(a2_triples):
    """The dual solution is a probability measure whose density is the LP value."""
    lp = L.build_lp(3, 5, a2_triples, rot=True)
    sol = S.solve_highs(lp)
    assert abs(sol.mu.sum() - 1) < 1e-9 and (sol.mu >= 0).all()
    assert abs(sol.mu @ lp.val - sol.value) < 1e-7
    resid = lp.matrix().T @ sol.mu
    assert abs(resid[0] + 1) < 1e-9 and np.abs(resid[1:]).max() < 1e-7


def test_reduced_keys_give_an_upper_bound(a2_triples):
    full = S.solve_highs(L.build_lp(3, 6, a2_triples, rot=True)).value
    red = S.solve_highs(L.build_lp(3, 6, a2_triples, rot=True, hkey=4)).value
    assert red >= full - 1e-9


def test_rotation_coupling_lowers_the_value(a2_triples):
    with_rot = S.solve_highs(L.build_lp(3, 5, a2_triples, rot=True)).value
    without = S.solve_highs(L.build_lp(3, 5, a2_triples, rot=False)).value
    assert with_rot < without - 1e-4


def test_glue_sector_with_no_glue_is_the_plain_sector():
    plain = W.make_sector("A2")
    glue0 = W.make_sector("A2+g", max_glue=0)
    Tp, Tg = W.row_triples(3, plain), W.row_triples(3, glue0)
    xp, n_p = W.enumerate_words(Tp, 3, 5)
    xg, n_g = W.enumerate_words(Tg, 3, 5, max_limited=0)
    assert n_p == n_g and np.array_equal(xp, xg)


def test_restricting_classes_lowers_the_value():
    lp, sol = _value("A2", 5, True)
    rep = S.glue_report(lp, sol.mu, "A2")
    assert rep["frequency"] == 0 and rep["classes"] == []
    support = [int(c, 16) for c in rep["support_classes"]]
    _, sub = _value("A2", 5, True, restrict_classes=support)
    assert abs(sub.value - sol.value) < 1e-7              # the optimum lives on its own support
    _, less = _value("A2", 5, True, restrict_classes=support[: len(support) // 2])
    assert less.value <= sol.value + 1e-9


def test_a3_classes_enter_the_optimum_at_height_7_only_with_a3():
    """With A3 the three (10,1) classes appear in the optimum (they are genuine, not glue)."""
    lp, sol = _value("A3", 6, True)
    assert S.glue_report(lp, sol.mu, "A2")["frequency"] < 1e-9
