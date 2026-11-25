"""Exact certificates: rational vertices, exact verification on every word, Bellman-Ford."""
from fractions import Fraction

import numpy as np
import pytest

from gol_density.thin import exact as E
from gol_density.thin import lp as L
from gol_density.thin import solve as S


@pytest.fixture(scope="module")
def vertex4(a2_triples):
    lp = L.build_lp(3, 4, a2_triples, rot=True)
    sol = S.solve_highs(lp, crossover=True)
    vr = E.vertex_certificate(lp, sol.info["col_status"], sol.info["row_status"])
    return lp, sol, vr


def test_exact_vertex_value(vertex4):
    lp, sol, vr = vertex4
    assert vr.ok and vr.value == Fraction(21, 41)


def test_exact_verification_on_every_word(vertex4, a2_triples):
    lp, sol, vr = vertex4
    cert = E.to_integer_certificate(vr.yq)
    worst, n = E.verify_exact(lp, a2_triples, cert)
    assert n == lp.n_all == 6152
    assert worst == 0                       # valid, and tight on some word
    assert cert.c == Fraction(21, 41)


def test_verification_rejects_a_lower_bound_and_a_perturbed_potential(vertex4, a2_triples):
    lp, sol, vr = vertex4
    cert = E.to_integer_certificate(vr.yq)
    low = E.ExactCertificate(cert.y.copy(), cert.den)
    low.y[0] -= 1                            # claim a bound smaller by 1/den
    assert E.verify_exact(lp, a2_triples, low)[0] > 0
    # raise one potential that sits on a tight word: some inequality must break
    rng = np.random.default_rng(0)
    broken = 0
    for j in rng.choice(np.arange(1, 1 + lp.nH), 20, replace=False):
        bad = E.ExactCertificate(cert.y.copy(), cert.den)
        bad.y[j] += 5 * cert.den
        broken += E.verify_exact(lp, a2_triples, bad)[0] > 0
    assert broken >= 15


def test_exact_vertex_at_3x6(a2_triples):
    lp = L.build_lp(3, 6, a2_triples, rot=True)
    sol = S.solve_highs(lp, crossover=True)
    vr = E.vertex_certificate(lp, sol.info["col_status"], sol.info["row_status"])
    assert vr.ok and vr.value == Fraction(39, 77)
    worst, n = E.verify_exact(lp, a2_triples, E.to_integer_certificate(vr.yq))
    assert worst == 0 and n == 111335


def test_bellman_ford_brackets_the_value(a2_triples):
    lp = L.build_lp(3, 5, a2_triples, rot=True)
    sol = S.solve_highs(lp)
    above = E.bellman_ford_certificate(lp, a2_triples, sol.y, Fraction(101, 199) + Fraction(1, 10 ** 6))
    assert above.valid and above.c >= Fraction(101, 199)
    below = E.bellman_ford_certificate(lp, a2_triples, sol.y, Fraction(101, 199) - Fraction(1, 10 ** 4))
    assert not below.valid and below.cycle_len > 0 and below.cycle_excess > 0


def test_code_index_multiword():
    rng = np.random.default_rng(0)
    tab = np.unique(rng.integers(0, 5, (200, 2)).astype(np.uint64), axis=0)
    q = tab[rng.integers(0, len(tab), 50)]
    assert (tab[E.code_index(tab, q)] == q).all()
    with pytest.raises(KeyError):
        E.code_index(tab, np.array([[99, 99]], dtype=np.uint64))


@pytest.mark.slow
def test_exact_vertex_of_an_ill_conditioned_basis():
    # A3 at 3x7: a fixed 40-bit refinement step diverged on the cluster (2026-11-15); the adaptive
    # step reaches the exact vertex 137/272, verified on every word
    from gol_density.thin import words as W
    T = W.row_triples(3, W.make_sector("A3"))
    lp = L.build_lp(3, 7, T, rot=True)
    sol = S.solve_highs(lp, crossover=True)
    vr = E.vertex_certificate(lp, sol.info["col_status"], sol.info["row_status"])
    assert vr.ok and vr.value == Fraction(137, 272)
    worst, n = E.verify_exact(lp, T, E.to_integer_certificate(vr.yq))
    assert worst == 0 and n == 541230
