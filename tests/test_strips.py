"""Open strips and regular certificates (gol_density.strips)."""
from fractions import Fraction

import numpy as np

from gol_density import pairwin, strips as S


def test_letters_round_trip():
    W = S.window_set("A3")
    for code in map(int, W[:200]):
        l, m, r = S.window_letters(code)
        back = 0
        for i, d in zip((-1, 0, 1), (l, m, r)):
            for row in (-1, 0, 1):
                for t in (0, 1):
                    if (d >> ((row + 1) + 3 * t)) & 1:
                        back |= 1 << pairwin.bit_index(i, row, t)
        assert back == code
        # the two row pairs of the middle letter share the middle row
        assert (S.top(m) >> 1) & 1 == S.bot(m) & 1 and (S.top(m) >> 3) & 1 == (S.bot(m) >> 2) & 1


def test_trivial_skeleton_a3_value_and_brute_force():
    W = S.window_set("A3")
    sk = S.trivial_skeleton()
    c = S.solve(W, sk)
    assert Fraction(c.eta).limit_denominator(100) == Fraction(1, 11)
    assert S.verify(W, sk, c, wmax=3) > -1e-7


def test_coupling_helps_and_fake_decodes():
    W = S.window_set("A3")
    sk = S.trivial_skeleton()
    c = S.solve(W, sk, couple=S.symmetry_tables(["rot"]))
    assert Fraction(c.eta).limit_denominator(100) == Fraction(1, 31)
    bands = S.fake_cycles(c)
    assert bands and abs(sum(w * len(l) for w, l, _ in bands) - 1) < 0.15  # greedy decomposition leaves a small rest
    # the bands are genuine 3-row strips: every column triple is an A3 window
    Wset = set(map(int, W))
    for w, letters, _ in bands[:5]:
        p = len(letters)
        for j in range(p):
            l, m, r = letters[j - 1], letters[j], letters[(j + 1) % p]
            code = 0
            for i, d in zip((-1, 0, 1), (l, m, r)):
                for row in (-1, 0, 1):
                    for t in (0, 1):
                        if (d >> ((row + 1) + 3 * t)) & 1:
                            code |= 1 << pairwin.bit_index(i, row, t)
            assert code in Wset


def test_bounded_potentials_cost_one_minus_beta():
    # stator lines (q = 2n, |dQ| = 2n + 2) force eta >= 1 - beta in q <= 2 eta |Q| + beta |dQ|
    W = S.window_set("A3")
    eta, osc = S.solve_bulk(W, S.trivial_skeleton(), 0.5)
    assert eta >= 1 - 0.5 - 1e-9


def test_exact_verification_matches_lp():
    W = S.window_set("A3")
    T = S.symmetry_tables(["rot"])
    c = S.solve(W, S.trivial_skeleton(), couple=T)
    ev = S.verify_exact(c, T)
    assert abs(float(ev) - c.eta) < 1e-5 and ev >= Fraction(1, 31) - Fraction(1, 10**6)


def test_extension_skeleton_versions_agree():
    """The numpy and the reference extension automata accept the same row pairs (A3, depth 1)."""
    W = S.window_set("A3")
    a, b = S.extension_skeleton_np(W, 1, "up"), S.extension_skeleton_py(W, 1, "up")
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        ka, kb = stack.pop()
        for g in range(16):
            na, nb = a.step(ka, g), b.step(kb, g)
            assert a.dead(na) == b.dead(nb)
            if not a.dead(na) and (na, nb) not in seen:
                seen.add((na, nb))
                stack.append((na, nb))
    assert len(seen) == 1064


def test_extension_down_is_flipped_up():
    """The cached downward automaton (upward one on flipped letters) accepts the same row pairs as
    the direct downward construction (A3, depth 1)."""
    W = S.window_set("A3")
    a, b = S.extension_skeleton(W, 1, "down"), S.extension_skeleton_np(W, 1, "down")
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        ka, kb = stack.pop()
        for g in range(16):
            na, nb = a.step(ka, g), b.step(kb, g)
            assert a.dead(na) == b.dead(nb)
            if not a.dead(na) and (na, nb) not in seen:
                seen.add((na, nb))
                stack.append((na, nb))



def test_lean_form_passes_edge_conditions():
    """An uncoupled certificate exported in the form of StripRegular.Edges satisfies the four edge
    conditions in integer arithmetic (A3, 2-local skeleton: eta 1/31 up to rounding)."""
    W = S.window_set("A3")
    sk = S.local_skeleton(2)
    c = S.solve(W, sk)
    F = S.lean_form(W, sk, c)
    assert S.check_lean_form(W, sk, F)
    assert abs(F["eta"] / F["denom"] - 1 / 31) < 1e-5


def test_pdhg_route_matches_highs():
    """The strip LP by restarted PDHG (gol_density.pdhg.SparseOperator) gives the HiGHS value, coupled
    (A3, 2-local skeleton: 1/31)."""
    import pytest
    pytest.importorskip("torch")
    W = S.window_set("A3")
    T = S.symmetry_tables(["rot", "flip", "swap"])
    sk = S.local_skeleton(2)
    c = S.solve(W, sk, couple=T, method="pdhg:1e-8:200000")
    assert abs(float(S.verify_exact(c, T)) - 1 / 31) < 1e-5


def test_arrays_route_matches_python():
    """The C product builder gives the same graph as build_product, and the array LP (HiGHS and the
    matrix-free PDHG) the same exact slack (A3, 3-local skeleton: 5/171)."""
    import pytest
    W = S.window_set("A3")
    sk = S.local_skeleton(3)
    P = S.build_product(W, sk)
    PA = S.build_product_arrays(W, sk)
    assert (PA.nverts, PA.nedges) == (P.nverts, len(P.edges))
    a = S.solve_arrays(PA, method="highspy-ipm")
    ea, ok, _ = S.exact_slack(PA, a.phi, 1 << 24)
    assert ok and abs(float(ea) - 5 / 171) < 1e-6
    pytest.importorskip("torch")
    b = S.solve_arrays(PA, method="mfpdhg:1e-7:200000")
    eb, okb, _ = S.exact_slack(PA, b.phi, 1 << 24)
    assert okb and abs(float(eb) - 5 / 171) < 1e-5
