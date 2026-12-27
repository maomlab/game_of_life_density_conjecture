"""Strips of pairs (x, F(x)) for all periods (search/strip_time_lp.py, ALL_PERIODS=1 of search/strip_implicit_lp.py)."""
import os
import subprocess
import sys

import numpy as np
import pytest

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'search'))


def test_windows():
    import strip_time_lp as T
    for kind, n, classes in (('p2', 44919, 3103), ('all', 94592, 12681)):
        ok, x, y = T.windows(kind)
        code, gens, orbits = T.generators(x, y, ok, kind == 'p2')
        assert (len(code), orbits) == (n, classes)
    # every pair (x, F(x)) of a random torus reads allowed windows only, and every period-2 pair allowed ones of period 2
    g = np.random.default_rng(1)
    a = g.integers(0, 2, (40, 40))

    def life(a):
        n = sum(np.roll(a, (i, j), (0, 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - a
        return ((n == 3) | ((a == 1) & (n == 2))).astype(int)
    ok = T.windows('all')[0]
    for _ in range(12):
        b = life(a)
        col = sum(np.roll(a, -r, 0) << (r + 1) for r in (-1, 0, 1)) | sum(np.roll(b, -r, 0) << (r + 4) for r in (-1, 0, 1))
        assert ok[np.roll(col, 1, 1), col, np.roll(col, -1, 1)].all()
        a = b


def test_time_term_telescopes():
    """The window term with ALL_PERIODS=1: f + psi(x) - psi(F(x)) sums to 0 over the eight images and the generations of an oscillator."""
    code = """
import sys; sys.path[:0] = ['search', 'src']
import numpy as np
import strip_implicit_lp as L
W = L.read_classes('')
assert len(W) == 94592
lut, nu, (r, c, v), cls = L.window_space(W)
f = np.bincount(r, v * np.random.default_rng(0).normal(size=nu)[c], len(W))
blinkers = np.zeros((9, 12), dtype=int); blinkers[4, 3:6] = 1; blinkers[1:3, 8:10] = 1
pulsar = np.zeros((17, 17), dtype=int)
for i in (2, 7, 9, 14):
    for j in (4, 5, 6, 10, 11, 12):
        pulsar[i, j] = pulsar[j, i] = 1
def life(a):
    n = sum(np.roll(a, (i, j), (0, 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - a
    return ((n == 3) | ((a == 1) & (n == 2))).astype(int)
for a0, p in ((blinkers, 2), (pulsar, 3)):
    tot, big = 0.0, 0.0
    for k in range(8):
        a = np.rot90(a0, k % 4) if k < 4 else np.rot90(a0.T, k % 4)
        s = a
        for t in range(p):
            b = life(a)
            col = sum(np.roll(a, -q, 0) << (q + 1) for q in (-1, 0, 1)) | sum(np.roll(b, -q, 0) << (q + 4) for q in (-1, 0, 1))
            w = lut[(np.roll(col, 1, 1) << 12) | (col << 6) | np.roll(col, -1, 1)]
            assert (w >= 0).all()
            tot += f[w].sum(); big += abs(f[w]).sum()
            a = b
        assert (a == s).all()
    assert big > 1 and abs(tot) < 1e-9 * big, (tot, big)
"""
    r = subprocess.run([sys.executable, '-c', code], cwd=ROOT, env=dict(os.environ, ALL_PERIODS='1'), capture_output=True, text=True)
    assert r.returncode == 0, r.stderr[-2000:]


@pytest.mark.parametrize('m, n, value', [(3, 3, 4 / 9), (3, 4, 0.5), (3, 5, 7 / 15), (4, 4, 0.5)])
def test_tori(m, n, value):
    r = subprocess.run([sys.executable, 'search/time_coupling_tori.py', str(m), str(n)], cwd=ROOT, capture_output=True, text=True)
    line = [x for x in r.stdout.splitlines() if 'largest density' in x][0]
    assert '(complete, equations missed by 0.0e+00)' in line and abs(float(line.split('frequencies: ')[1].split()[0]) - value) < 1e-6


def test_checker_windows_and_time_term():
    """The independent checker's own window list and its reading of psi: over the generations of a pulsar the time term sums to 0, and a period-2 list is not enough for it."""
    import strip_bf_implicit as B
    import strip_implicit_lp as L
    from gol_density import pairwin
    W = B.all_period_windows()
    assert np.array_equal(W, L.all_period_windows()) and len(W) == 94592
    assert np.isin(np.flatnonzero(pairwin.admissible_table()), W).all()
    D, g = 1 << 20, np.random.default_rng(3)
    psi = g.integers(-D, D, 512)
    z = dict(XD=np.zeros(1 + len(W), dtype=np.int64), D=D, keys_phi=np.array([0]), W=W, Wg=W, names=np.array(['rot']), eta_num=0, eta_den=1)

    class Cert(dict):
        files = property(lambda self: list(self))
    plain, timed = (B.coupled_weights(Cert(z, **k), W, D, 1)['WX'] for k in ({}, {'psi': psi}))
    a = np.zeros((17, 17), dtype=int)
    for i in (2, 7, 9, 14):
        for j in (4, 5, 6, 10, 11, 12):
            a[i, j] = a[j, i] = 1
    start, tot, moved = a, 0, 0
    for _ in range(3):
        n = sum(np.roll(a, (i, j), (0, 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - a
        b = ((n == 3) | ((a == 1) & (n == 2))).astype(int)
        col = sum(np.roll(a, -q, 0) << (q + 1) for q in (-1, 0, 1)) | sum(np.roll(b, -q, 0) << (q + 4) for q in (-1, 0, 1))
        w = (np.roll(col, 1, 1) << 12) | (col << 6) | np.roll(col, -1, 1)
        t = int((timed[w] - plain[w]).sum())
        tot, moved, a = tot + t, moved + abs(t), b
    assert (a == start).all() and tot == 0 and moved > 0


@pytest.mark.parametrize('w', [4, 5])
def test_wider_time_blocks(w):
    """TIME_WIDTH=w: the block codes that the solver reads off a vertex (both row pairs' states and the letter) are those of the strip, and Theta(x) - Theta(F(x)) sums to 0 over the generations and the flip."""
    import strip_time_words as T
    n, N = w - 1, sum(16 ** i for i in range(w))
    first = [sum(16 ** i for i in range(d)) for d in range(w + 1)]          # the automaton of the last n letters: states by word length, then by word
    tab = np.zeros((N, 16), dtype=np.int64)
    for d in range(w):
        i = np.arange(16 ** d)[:, None] * 16 + np.arange(16)
        tab[first[d]:first[d + 1]] = first[d + 1] + i if d < n else first[n] + i % 16 ** n
    a = np.zeros((17, 17), dtype=int)
    for i in (2, 7, 9, 14):
        for j in (4, 5, 6, 10, 11, 12):
            a[i, j] = a[j, i] = 1
    gens = [a]
    for _ in range(3):
        s = sum(np.roll(gens[-1], (i, j), (0, 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - gens[-1]
        gens.append(((s == 3) | ((gens[-1] == 1) & (s == 2))).astype(int))
    assert (gens[3] == a).all()
    theta = np.random.default_rng(w).normal(size=8 ** w // 2 + 8 ** w)
    tot, big = 0.0, 0.0
    for t in range(3):
        x, y = gens[t], gens[t + 1]
        col = sum(np.roll(x, -r, 0) << (r + 1) for r in (-1, 0, 1)) | sum(np.roll(y, -r, 0) << (r + 4) for r in (-1, 0, 1))
        top = np.roll(x, 1, 0) | (x << 1) | (np.roll(y, 1, 0) << 2) | (y << 3)
        bot = np.roll(x, -1, 0) | (x << 1) | (np.roll(y, -1, 0) << 2) | (y << 3)                                       # read upside down: the outer row first
        k, q = (sum(np.roll(z, n - 1 - j, 1) << (4 * (n - 1 - j)) for j in range(n)) + first[n] for z in (top, bot))       # the states after the last n columns
        key = ((np.roll(col, 1, 1) << 56) | (col << 50) | (k << 25) | q).ravel().astype(np.uint64)
        hist, at, ids = T.columns(tab, key, w)
        c = np.roll(col, -1, 1).ravel()
        ix, iy = (hist >> np.uint64(32)).astype(np.int64) * 8 + (c & 7), (hist & np.uint64(0xFFFFFFFF)).astype(np.int64) * 8 + (c >> 3)
        for z, i in ((x, ix), (y, iy)):
            cells = np.stack([np.stack([np.roll(z, (-r, w - 2 - j), (0, 1)) for r in (-1, 0, 1)], -1) for j in range(w)], -1).reshape(-1, 3, w)
            assert np.array_equal(i, sum(cells[:, r, j] << (r + 3 * (w - 1 - j)) for r in range(3) for j in range(w)))
            assert np.array_equal(at[i], at[sum(cells[:, 2 - r, j] << (r + 3 * (w - 1 - j)) for r in range(3) for j in range(w))])
        full = T.blocks(theta[:len(ids)], ids, w)
        assert np.array_equal(full, theta[:len(ids)][at])
        tot, big = tot + (full[ix] - full[iy]).sum(), big + abs(full[ix] - full[iy]).sum()
    assert big > 1 and abs(tot) < 1e-9 * big


def _suffix_automaton(depth_of, n):
    """States: words over the 16 letters kept to their last d letters, d = depth_of(the last two letters) for long words; start: the empty word.  A state knows at most what it keeps."""
    num, todo, rows = {(): 0}, [()], []
    for u in todo:
        r = []
        for g in range(16):
            v = u + (g,)
            if len(u) >= n or (u and u[0] == 's'):        # past the start: 's' marks words that are full
                v = tuple(z for z in v if z != 's')
                v = ('s',) + v[-depth_of(v[-2:]):]
            if v not in num:
                num[v] = len(num)
                todo.append(v)
            r.append(num[v])
        rows.append(r)
    return np.array(rows, dtype=np.int64)


def test_tie_with_bounds_for_states_that_know_less():
    """TIME_BOUNDS=1: at every place of an oscillator the slots read off a vertex are upper and lower bounds of Theta on the true blocks, equal to it where the state knows enough; the links hold
    for them; and the multipliers of the links balance the bounds' columns."""
    import strip_time_words as T
    w, rng = 5, np.random.default_rng(3)
    depth = {(a, b): 2 + (a * 7 + b * 5) % 2 for a in range(16) for b in range(16)}
    tab = _suffix_automaton(lambda v: depth[v], 3)
    known = T.known_bits(tab, w - 1)
    assert (known[0] == 16).all() and (known[1:, 0] >= 0).all() and (known[:, 2] == -1).any() and ((known[:, 2] >= 0) & (known[:, 2] < 16)).any()
    a = np.zeros((17, 17), dtype=int)
    for i in (2, 7, 9, 14):
        for j in (4, 5, 6, 10, 11, 12):
            a[i, j] = a[j, i] = 1
    gens = [a]
    for _ in range(3):
        c = sum(np.roll(gens[-1], (i, j), (0, 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - gens[-1]
        gens.append(((c == 3) | ((gens[-1] == 1) & (c == 2))).astype(int))
    gens += [rng.integers(0, 2, (17, 17)) for _ in range(2)]
    U, L, none = T.slots(w)
    seen = set()
    for x, y in zip(gens[:-1], gens[1:]):
        col = sum(np.roll(x, -r, 0) << (r + 1) for r in (-1, 0, 1)) | sum(np.roll(y, -r, 0) << (r + 4) for r in (-1, 0, 1))
        top = np.roll(x, 1, 0) | (x << 1) | (np.roll(y, 1, 0) << 2) | (y << 3)
        bot = np.roll(x, -1, 0) | (x << 1) | (np.roll(y, -1, 0) << 2) | (y << 3)
        st = [np.zeros((17, 17), dtype=np.int64) for _ in range(2)]
        for j in range(8 - 17, 17):                                          # run around the torus: the state after column j
            for z, g in zip(st, (top, bot)):
                z[:, j] = tab[z[:, j - 1] if j > 8 - 17 else 0, g[:, j]]
        for j in range(17):                                                  # once more, now from states that have forgotten the start
            for z, g in zip(st, (top, bot)):
                z[:, j] = tab[z[:, j - 1], g[:, j]]
        key = ((np.roll(col, 1, 1) << 56) | (col << 50) | (st[0] << 25) | st[1]).ravel().astype(np.uint64)
        hist, at, ids, link = T.columns_bounds(tab, key, w)
        val = T.with_bounds(rng.normal(size=len(ids)), at, ids, w)
        assert (val[link[0]] <= val[link[1]]).all()
        c = np.roll(col, -1, 1).ravel()
        ix, iy = (hist >> np.uint64(32)).astype(np.int64) * 8 + (c & 7), (hist & np.uint64(0xFFFFFFFF)).astype(np.int64) * 8 + (c >> 3)
        for z, i, low in ((x, ix, False), (y, iy, True)):
            cells = np.stack([np.stack([np.roll(z, (-r, w - 2 - j), (0, 1)) for r in (-1, 0, 1)], -1) for j in range(w)], -1).reshape(-1, 3, w)
            true = val[at[sum(cells[:, r, j] << (r + 3 * (w - 1 - j)) for r in range(3) for j in range(w))]]
            got, exact = val[at[i]], i < 8 ** w
            assert (i < 8 * none).all() and (got[exact] == true[exact]).all() and ((got <= true) if low else (got >= true)).all()
            seen |= {n for n, o in (L if low else U).items() if ((i >= 8 * o) & (i < 8 * o + 8 ** (n + 1))).any()}
        m = rng.random(len(c))
        lam = T.link_multipliers(np.bincount(ix, m, 8 * none), np.bincount(iy, m, 8 * none), at, link, w)
        N = len(val)
        net = np.bincount(at, np.bincount(ix, m, 8 * none) - np.bincount(iy, m, 8 * none), N) + np.bincount(link[0], lam, N) - np.bincount(link[1], lam, N)
        assert (lam >= 0).all() and np.abs(net[len(ids):]).max() < 1e-12 and np.abs(net[:len(ids)]).max() > 0.01
    assert seen == set(U)


def test_tie_with_bounds_is_the_tie_if_all_letters_are_known():
    import strip_time_words as T
    w, n = 4, 3
    N, first = sum(16 ** i for i in range(w)), [sum(16 ** i for i in range(d)) for d in range(w + 1)]
    tab = np.zeros((N, 16), dtype=np.int64)
    for d in range(w):
        i = np.arange(16 ** d)[:, None] * 16 + np.arange(16)
        tab[first[d]:first[d + 1]] = first[d + 1] + i if d < n else first[n] + i % 16 ** n
    rng = np.random.default_rng(0)
    cols = rng.integers(0, 64, (5000, 3))
    top, bot = ((cols & 1) | ((cols >> 1 & 1) << 1) | ((cols >> 3 & 1) << 2) | ((cols >> 4 & 1) << 3)), ((cols >> 2 & 1) | ((cols >> 1 & 1) << 1) | ((cols >> 5 & 1) << 2) | ((cols >> 4 & 1) << 3))
    k, q = (first[n] + (z[:, 0] * 256 + z[:, 1] * 16 + z[:, 2]) for z in (top, bot))
    key = ((cols[:, 1] << 56) | (cols[:, 2] << 50) | (k << 25) | q).astype(np.uint64)
    h0, at0, ids0 = T.columns(tab, key, w)
    h1, at1, ids1, link = T.columns_bounds(tab, key, w)
    assert np.array_equal(h0, h1) and np.array_equal(ids0, ids1) and np.array_equal(at0, at1[:len(at0)]) and link.shape[1] == 0


@pytest.mark.parametrize('w', [4, 5])
def test_checker_reads_the_wider_blocks(w, tmp_path):
    """The independent checker finds the columns read by each state on its own (write_time_term): the codes it stores give the 3 x w blocks of the strip, and a table whose states forget a column is refused."""
    import strip_bf_implicit as C
    n, N = w - 1, sum(16 ** i for i in range(w))
    first = [sum(16 ** i for i in range(d)) for d in range(w + 1)]
    tab = np.zeros((N, 16), dtype=np.int64)
    for d in range(w):
        i = np.arange(16 ** d)[:, None] * 16 + np.arange(16)
        tab[first[d]:first[d + 1]] = first[d + 1] + i if d < n else first[n] + i % 16 ** n
    theta = np.random.default_rng(w).integers(-10 ** 9, 10 ** 9, 8 ** w)
    out = str(tmp_path / 'time.bin')
    assert C.write_time_term(out, theta, tab) == w
    raw = open(out, 'rb').read()
    L = np.frombuffer(raw, dtype=np.int32, count=4 * N, offset=8).reshape(4, N)
    assert np.frombuffer(raw, dtype=np.int64, count=1)[0] == w and np.array_equal(np.frombuffer(raw, dtype=np.int64, offset=8 + 16 * N), theta)
    assert (L >= 0).all() and (L[:, 0] == 0).all()
    rng = np.random.default_rng(1)
    for _ in range(50):
        x, y = rng.integers(0, 2, (2, 3, w))                                # rows -1, 0, 1 of x and F(x); any cells will do here
        k = q = 0
        for j in range(n):
            k = tab[k, x[0, j] | x[1, j] << 1 | y[0, j] << 2 | y[1, j] << 3]
            q = tab[q, x[1, j] | x[2, j] << 1 | y[1, j] << 2 | y[2, j] << 3]
        for z, a, b in ((x, 0, 1), (y, 2, 3)):
            assert (int(L[a, k] | L[b, q]) << 3 | int(z[:, -1] @ [1, 2, 4])) == sum(int(z[r, j]) << (r + 3 * (w - 1 - j)) for r in range(3) for j in range(w))
    bad = tab.copy()
    bad[first[n], 1] = bad[first[n], 0]
    with pytest.raises(AssertionError):
        C.write_time_term(out, theta, bad)
