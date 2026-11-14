"""The 3x3 pair-window encoding, admissibility and symmetry classes."""
import numpy as np

from gol_density import life, pairwin


def test_counts():
    adm = pairwin.admissible_table()
    assert adm.sum() == 44919
    assert len(pairwin.classes(adm)) == 3103


def test_admissible_matches_brute_force_on_a_sample():
    """Admissible means: some 5x5 surrounding makes the rule hold at all nine cells in both
    directions, as far as the window can tell.  Check the definition directly on random codes."""
    rng = np.random.default_rng(1)
    adm = pairwin.admissible_table()
    for code in rng.integers(0, pairwin.NCODES, 300):
        a, b = pairwin.to_arrays(int(code))
        ok = True
        for (x, cur, nxt) in [(a, a, b), (b, b, a)]:
            for r in range(3):
                for c in range(3):
                    vis = [x[rr][cc] for rr in range(max(0, r - 1), min(3, r + 2))
                           for cc in range(max(0, c - 1), min(3, c + 2)) if (rr, cc) != (r, c)]
                    hid = 8 - len(vis)
                    want = nxt[r][c]
                    ok &= any(((n == 3) or (cur[r][c] and n == 2)) == bool(want)
                              for n in range(sum(vis), sum(vis) + hid + 1))
        assert ok == adm[code]


def test_symmetries_form_a_group_action():
    codes = np.arange(pairwin.NCODES)
    rot = pairwin.rot90_table()
    r4 = rot[rot[rot[rot[codes]]]]
    assert (r4 == codes).all()
    sw = pairwin.phase_swap_table()
    assert (sw[sw] == codes).all()
    canon = pairwin.canon_table()
    assert (canon[rot] == canon).all() and (canon[sw] == canon).all()
    assert (canon[canon] == canon).all() and (canon <= codes).all()
    adm = pairwin.admissible_table()
    assert (adm[rot] == adm).all() and (adm[sw] == adm).all()


def test_array_roundtrip_and_render():
    for code in (0, 0x09d4e, 0x3ffff, 0x15aa):
        a, b = pairwin.to_arrays(code)
        assert pairwin.from_arrays(a, b) == code
    assert pairwin.render(0x15aa).splitlines() == [".S.", "S.X", ".XX"]


def test_window_codes_of_a_torus_oscillator():
    # a blinker in a 6x6 torus
    A = np.zeros((6, 6), dtype=int)
    A[2, 1:4] = 1
    B = life.step(A)
    assert life.is_period2(A, B) and not np.array_equal(A, B)
    codes = pairwin.window_codes(A, B)
    assert pairwin.admissible_table()[codes].all()
    # the window at the blinker's centre: row of three in generation 0, column of three in generation 1
    a, b = pairwin.to_arrays(int(codes[2, 2]))
    assert a.tolist() == [[0, 0, 0], [1, 1, 1], [0, 0, 0]] and b.tolist() == [[0, 1, 0], [0, 1, 0], [0, 1, 0]]


def test_static_and_complementary():
    codes = np.arange(pairwin.NCODES)
    adm = pairwin.admissible_table()
    assert (pairwin.is_static(codes) & adm).sum() == 259
    assert (pairwin.is_complementary(codes) & adm).sum() == 24
