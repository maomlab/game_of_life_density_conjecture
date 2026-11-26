"""The matching conjecture H1: exact tests and controls."""
import numpy as np
import pytest

from gol_density import hall, life, witnesses


def test_stripes_have_a_perfect_matching():
    x = np.zeros((8, 8), dtype=int)
    x[::2, :] = 1
    s, d, m = hall.matching_on_torus(x, x)
    assert s == d == m == 32


def test_matching_fails_without_enough_dead_cells():
    """Not a Life configuration: a full torus of 'stators' with one dead cell cannot be matched."""
    a = np.ones((4, 4), dtype=int)
    a[0, 0] = 0
    s, d, m = hall.matching_on_torus(a, a)
    assert (s, d, m) == (15, 1, 1)


@pytest.mark.parametrize("name", ["torus_8x14", "family_10_1_period_144"])
def test_witnesses_have_perfect_radius_1_matchings(name):
    A, B, _ = witnesses.arrays(witnesses.load()[name])
    s, d, m = hall.matching_on_torus(A, B)
    assert s == d == m                       # density 1/2: S and D are matched perfectly
    assert life.stator_dead_excess(A, B) == 0


@pytest.mark.parametrize("ab,core", [((2, 1), 106), ((3, 1), 432), ((3, 2), 1517), ((4, 1), 2528)])
def test_h1_holds_in_small_families(ab, core):
    res = hall.family_hall_test(*ab)
    assert res.core_states == core           # the same core as csrc/fam_core*
    assert res.holds and res.max_deficiency == 0 and not res.diverged
    assert res.max_lead <= 2


@pytest.mark.parametrize("adjacency", ["orth", "diag"])
def test_restricted_matchings_fail(adjacency):
    """Control: matching stators to edge neighbours only, or to corner neighbours only, is violated
    in family (3,1); the test finds the violators."""
    res = hall.family_hall_test(3, 1, adjacency=adjacency, maxpass=200)
    assert not res.holds and res.diverged


@pytest.mark.slow
def test_h1_holds_in_family_5_1():
    res = hall.family_hall_test(5, 1)
    assert res.core_states == 23210 and res.holds and res.max_lead == 2


@pytest.mark.ctools
def test_core_from_c_tool_matches_brute_force(tmp_path):
    import subprocess

    from gol_density import allowed, ctools

    ctools.write_tables(tmp_path / "t.bin", allowed.allowed_table("A3"))
    core = tmp_path / "core.u64"
    subprocess.run([ctools.find_tool("fam_core_fast"), "4", "1", str(tmp_path / "t.bin"), str(core), "16", "2"],
                   capture_output=True, check=True)
    U1, V1, r = hall.core_from_states(4, 1, np.fromfile(core, dtype=np.int64))
    U0, V0, _ = hall.family_core(4, 1)
    e0 = set(zip(U0.tolist(), V0.tolist()))
    assert e0 == set(zip(U1.tolist(), V1.tolist()))


@pytest.mark.parametrize("p,words,core", [(3, 3720, 160), (4, 50523, 2181)])
def test_h1_holds_for_small_vertical_periods(p, words, core):
    res = hall.vperiod_hall_test(p)
    assert (res.words, res.core_words) == (words, core)
    assert res.holds and res.max_deficiency == 0 and res.max_lead <= 2


def test_restricted_matchings_fail_on_cylinders():
    for adjacency in ("orth", "diag"):
        res = hall.vperiod_hall_test(3, adjacency=adjacency, maxpass=100)
        assert not res.holds and res.diverged


@pytest.mark.slow
def test_h1_holds_for_vertical_period_5():
    res = hall.vperiod_hall_test(5)
    assert res.words == 803109            # the count of csrc/vper_tight
    assert res.holds and res.max_lead == 2


def test_degree3_matching_rule_for_still_lifes():
    """The stored local rule is a fractional matching on every still-life patch (exact check)."""
    valid, patches, largest, den = hall.verify_degree3_rule(hypothesis="still")
    assert valid and patches == 245567 and largest == den == 4


@pytest.mark.slow
def test_degree3_matching_rule_under_elkies_hypothesis():
    """... and on every patch in which live cells have at most 3 live neighbours; even when only the
    8 neighbours of the centre are constrained."""
    valid, patches, largest, den = hall.verify_degree3_rule(hypothesis="visible")
    assert valid and patches == 4006830 and largest == den == 4
    valid, patches, largest, den = hall.verify_degree3_rule(hypothesis="inner")
    assert valid and patches == 4364936 and largest == den == 4


def test_a_broken_rule_is_rejected():
    F, den = hall.degree3_rule()
    bad = F.copy()
    pat = 0b00000010                      # one live neighbour (above); move a quarter onto another dead neighbour
    ks = [k for k in range(8) if F[pat * 8 + k] > 0]
    bad[pat * 8 + ks[0]] += 1
    bad[pat * 8 + ks[1]] -= 1
    valid, _, largest, _ = hall.verify_degree3_rule(bad, den, hypothesis="still")
    assert largest >= den                 # still a unit in total; the check decides
    worse = F.copy()
    worse[pat * 8 + ks[0]] += 1           # sends more than one unit
    assert not hall.verify_degree3_rule(worse, den, hypothesis="still")[0]


def test_rule_applied_to_still_lifes():
    """On actual still lifes every dead cell receives at most 4 quarters and the total is #live."""
    stripes = np.zeros((8, 8), dtype=int)
    stripes[::2, :] = 1
    blocks = np.zeros((8, 8), dtype=int)
    blocks[0:2, 0:2] = blocks[0:2, 4:6] = blocks[4:6, 0:2] = blocks[4:6, 4:6] = 1
    for x in (stripes, blocks):
        assert np.array_equal(life.step(x), x)
        load = hall.apply_degree3_rule(x)
        assert load.max() <= 4 and load[x == 1].max() == 0 and load.sum() == 4 * x.sum()


def test_lean_tables_match_the_stored_rule():
    """GolDensity/Matching.lean checks, in the kernel, the same rule that the package verifies."""
    import re
    from pathlib import Path

    src = Path(__file__).resolve().parents[1] / "GolDensity" / "Matching.lean"
    if not src.exists():
        pytest.skip("Lean sources not present")
    text = src.read_text()
    F, den = hall.degree3_rule()
    for name, val in (("loT", 1), ("hiT", 2)):
        body = re.search(rf"def {name} : List ℕ := \[(.*?)\]", text, re.S).group(1)
        tabs = [int(t, 16) for t in body.replace("\n", "").split(",")]
        want = [sum(1 << p for p in range(256) if F[p * 8 + k] == val) for k in range(8)]
        assert tabs == want


def test_the_private_neighbour_strengthening_fails_in_a_real_oscillator():
    # every dead neighbour of a stator of the 8x14 witness touches >= 2 stators, and already two
    # adjacent stators share all four of their dead neighbours (yet have 4 >= 2 of them: Hall holds)
    A, B, _ = witnesses.arrays(witnesses.load()["torus_8x14"])
    ty = life.cell_types(A, B)
    assert (hall.private_neighbour_core(ty, ty == 3, periodic=True) == (ty == 3)).all()
    big = np.tile(ty, (2, 2))
    pairs = 0
    for r in range(1, big.shape[0] - 1):
        for c in range(1, big.shape[1] - 2):
            if big[r, c] == 3 and big[r, c + 1] == 3:
                T = np.zeros(big.shape, dtype=bool)
                T[r, c] = T[r, c + 1] = True
                pairs += hall.private_neighbour_core(big, T).sum() == 2
    assert pairs > 0
    # a block (still life) peels completely: its corner cells have private dead neighbours
    blk = np.zeros((4, 4), dtype=np.int64)
    blk[1:3, 1:3] = 1
    t = life.cell_types(blk, blk)
    assert not hall.private_neighbour_core(t, t == 3).any()


def test_h1_is_false_a_verified_violator():
    """The radius-1 matching conjecture fails: six stators with five always-dead neighbours."""
    import json
    from importlib import resources

    w = json.loads(resources.files("gol_density").joinpath("data", "h1_counterexamples.json").read_text())
    w = w["h1_violator_torus_20x20"]
    A = np.array([[int(ch in "SX") for ch in r] for r in w["rows"]])
    B = np.array([[int(ch in "SY") for ch in r] for r in w["rows"]])
    assert life.is_period2(A, B) and (A != B).any()
    ty = life.cell_types(A, B)
    H, W = ty.shape
    U = [tuple(u) for u in w["U"]]
    assert all(ty[u] == 3 for u in U)
    nd = {((r + a) % H, (c + b) % W) for r, c in U for a in (-1, 0, 1) for b in (-1, 0, 1)
          if (a or b) and ty[(r + a) % H, (c + b) % W] == 0}
    assert sorted(nd) == sorted(tuple(d) for d in w["dead_neighbours_of_U"]) and len(nd) == len(U) - 1
    # U spans rows 0..4 and columns 0..2: with its neighbourhood it does not wrap around the torus
    assert max(r for r, _ in U) + 2 < H and max(c for _, c in U) + 2 < W
    assert hall.matching_on_torus(A, B)[2] == (ty == 3).sum() - 1        # radius 1: one stator short
    assert hall.matching_on_torus(A, B, radius=2)[2] == (ty == 3).sum()  # radius 2: perfect


def test_half_boundary_inequality_for_still_lifes():
    """#live(Q) - #dead(Q) <= 1/2 * (orthogonal edges leaving Q) in every still life: the stored
    flow rule is checked on every 21-cell plus consistent with a still life (exact)."""
    ok, patches, largest = hall.verify_half_boundary_still_rule()
    assert ok and patches == 98434 and largest == 0.5


def test_half_boundary_rule_on_a_block_is_tight():
    """A block of four live cells: excess 4, eight boundary edges, so the constant 1/2 is sharp; and
    the rule saturates every edge leaving the block."""
    flows, den = hall.half_boundary_still_rule()
    g = np.zeros((8, 8), dtype=np.int64)
    g[3:5, 3:5] = 1
    ctx = lambda r, c, tr: sum(int(g[(r + (dc if tr else dr)) % 8, (c + (dr if tr else dc)) % 8]) << i  # noqa: E731
                               for i, (dr, dc) in enumerate(hall._EDGE_CTX))
    out = sum(flows.get(ctx(r, 4, False), 0) for r in (3, 4)) - sum(flows.get(ctx(r, 2, False), 0) for r in (3, 4)) \
        + sum(flows.get(ctx(4, c, True), 0) for c in (3, 4)) - sum(flows.get(ctx(2, c, True), 0) for c in (3, 4))
    assert out == 8 * den // 2
