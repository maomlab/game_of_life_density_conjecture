"""Strips with a third generation (search/marked_graph.py, marked_sea.py, marked_lp.py) against real oscillators on tori.

For any values of the unknowns, the rows that an oscillator reads, summed over its cells, its generations and its eight images, must give the sum of chi - eta: every other term telescopes.
This checks the marks, the step graph (every step of the oscillator is a row), the coupling and both ties at once."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'search'))
torch = pytest.importorskip('torch')
gpu = pytest.mark.skipif(not torch.cuda.is_available() or not os.path.exists(os.path.join(ROOT, 'bin', 'libmarked_rows.so')), reason='needs a GPU and hpc/tools/build_cuda.sh marked_rows')


def life(x):
    n = sum(np.roll(x, (i, j), (0, 1)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - x
    return ((n == 3) | ((x == 1) & (n == 2))).astype(np.int64)


def cycle(x, most=400):
    seen, xs = {}, []
    for t in range(most):
        k = x.tobytes()
        if k in seen:
            return np.stack(xs[seen[k]:])
        seen[k] = t
        xs.append(x)
        x = life(x)
    return None


def oscillators():
    """a glider on a 7 x 8 torus, and cycles of random soups with a cell of a longer period"""
    g = np.zeros((7, 8), dtype=np.int64)
    g[[0, 1, 2, 2, 2], [1, 2, 0, 1, 2]] = 1
    out, rng = [cycle(g)], np.random.default_rng(5)
    while len(out) < 6:
        m, n = rng.integers(5, 9, 2)
        X = cycle((rng.random((m, n)) < 0.4).astype(np.int64))
        if X is not None and 2 < len(X) < 60:
            out.append(X)
    return out


def images(X):
    for Y in (X, X.transpose(0, 2, 1)):
        for f in (Y, Y[:, ::-1], Y[:, :, ::-1], Y[:, ::-1, ::-1]):
            yield f


def columns(X, Y):
    """letters of the strip centred at every cell (row r, column i): bits 0-2 rows r - 1, r, r + 1 of x, 3-5 of y"""
    return sum(np.roll(X, -d, 1) << (d + 1) | np.roll(Y, -d, 1) << (d + 4) for d in (-1, 0, 1))


def window_set(osc):
    ok = np.zeros(1 << 18, dtype=bool)
    for X in osc:
        for Z in images(X):
            c = columns(Z, np.roll(Z, -1, 0))
            ok[(np.roll(c, 1, 2) << 12) | (c << 6) | np.roll(c, -1, 2)] = True
    return ok


@pytest.fixture(scope='module')
def problem(tmp_path_factory):
    import marked_graph as MG
    import marked_sea as MS
    osc = oscillators()
    wl, d = window_set(osc), tmp_path_factory.mktemp('marked')
    from strip_time_lp import windows
    assert not (wl & ~windows('all')[0].ravel()).any()
    k = np.arange(16 ** 2)                                  # a period-2 table of the last two letters, with a letter pair that it rejects
    two = (k[:, None] * 16 + np.arange(16)) % 256
    two[two == 3 * 16 + 12] = -1
    out = {}
    for name, T in dict(words=MG.local(3, 2), longer=MG.local(4, 2), sea=MS.sea_table(two), drop=MS.drop_table(two)).items():
        p = str(d / name)
        MG.build(T, wl, p, 22)
        n = len(MG.load(p)['c'])
        T = MG.reduce(T, np.fromfile(p + '.used', dtype=np.uint8))
        MG.build(T, wl, p, 22)
        out[name] = (T, MG.load(p))
        assert len(out[name][1]['c']) == n
    for name in ('words', 'drop'):                          # without the rows that no oscillator reads: those of the oscillators here must still be there
        MG.prune(str(d / name), str(d / name) + '_pruned')
        out[name + '_pruned'] = (out[name][0], MG.load(str(d / name) + '_pruned'))
        assert len(out[name + '_pruned'][1]['c']) < len(out[name][1]['c']) or os.environ.get('TWO') == '1'
    return osc, wl, out


def row_numbers(T, ed, X):
    """the row of every strip step (t, r, i): column i is b, the letter i + 1 is read"""
    flip3 = np.array([((e & 1) << 2) | (e & 2) | (e >> 2) for e in range(8)])
    Y, Z = np.roll(X, -1, 0), np.roll(X, -2, 0)
    M, c = (X ^ Z) * (os.environ.get('TWO', '0') != '1'), columns(X, Y)       # TWO=1: two generations, no marks
    n = X.shape[2]
    top = np.roll(X, 1, 1) | X << 1 | np.roll(Y, 1, 1) << 2 | Y << 3        # rows r - 1 (outer), r (inner)
    bot = np.roll(X, -1, 1) | X << 1 | np.roll(Y, -1, 1) << 2 | Y << 3
    up, dn = np.roll(M, 1, 1), np.roll(M, -1, 1)
    e, f = top | np.roll(up | M << 1, 1, 2) << 4, bot | np.roll(dn | M << 1, 1, 2) << 4                  # with the marks of the column before
    k, q = np.zeros(X.shape[:2], dtype=np.int64), np.zeros(X.shape[:2], dtype=np.int64)
    K, Q = np.zeros(X.shape, dtype=np.int64), np.zeros(X.shape, dtype=np.int64)
    for j in range(60 * n):                                 # until the runs no longer remember the start
        i = j % n
        m = 15 if j == 0 else 63                            # a run starts without the marks of the column before, as the seeds of the graph do
        k, q = T['tab'][k, e[:, :, i] & m], T['tab'][q, f[:, :, i] & m]
        assert (k >= 0).all() and (q >= 0).all()
        same = (K[:, :, i] == k).all() and (Q[:, :, i] == q).all()
        K[:, :, i], Q[:, :, i] = k, q
        if same and j > 40:
            break
    mk = lambda a, b, k_, q_: a.astype(np.uint64) << np.uint64(56) | b.astype(np.uint64) << np.uint64(50) | k_.astype(np.uint64) << np.uint64(25) | q_.astype(np.uint64)   # noqa: E731
    fl = lambda a: flip3[a & 7] | flip3[a >> 3] << 3   # noqa: E731
    a, nx = np.roll(c, 1, 2), np.roll(c, -1, 2)
    k1, k2 = mk(a, c, K, Q), mk(fl(a), fl(c), Q, K)
    byte1, byte2 = nx | up << 6 | dn << 7, fl(nx) | dn << 6 | up << 7
    first = np.concatenate([[0], np.cumsum(ed['deg'].astype(np.int64))])
    out = np.zeros(X.shape, dtype=np.int64)
    for p in np.ndindex(X.shape):
        key, byte = (k1[p], byte1[p]) if k1[p] < k2[p] else (k2[p], byte2[p])
        v = np.searchsorted(ed['key'], key)
        assert ed['key'][v] == key, 'a step of the oscillator has no vertex'
        at = np.flatnonzero(ed['c'][first[v]:first[v + 1]] == byte)
        assert len(at) == 1, 'a step of the oscillator has no row'
        out[p] = first[v] + at[0]
    return out


def silent_chain(T, k, m1, m2):
    """the states that a run passes before it reads its next letter, which has the marks m1 and is followed by one with the marks m2 (marked_sea.drop_table)"""
    out = [(k, 0)]
    while T['last'][k] >> 20 & 1:
        if T['kind'][k] == 2:
            e = 51 if m1 else 60
        elif m2:
            assert not m1
            e = 48
        else:
            assert not m1
            break
        k = T['tab'][k, e]
        assert k >= 0
        out.append((k, e))
    return out


def rows_with_silent_steps(T, ed, X):
    """all rows that the strips of X read, silent steps included"""
    flip3 = [((e & 1) << 2) | (e & 2) | (e >> 2) for e in range(8)]
    fl = [flip3[e & 7] | flip3[e >> 3] << 3 for e in range(64)]
    Y, Z = np.roll(X, -1, 0), np.roll(X, -2, 0)
    M, c = X ^ Z, columns(X, Y)
    n = X.shape[2]
    first = np.concatenate([[0], np.cumsum(ed['deg'].astype(np.int64))])
    pairs = {}                                              # chains per (t, outer row, inner row)

    def chains(t, r, d):
        if (t, r, d) not in pairs:
            o = (r + d) % X.shape[1]
            g = X[t, o] | X[t, r] << 1 | Y[t, o] << 2 | Y[t, r] << 3
            m = np.roll(M[t, o] | M[t, r] << 1, 1)          # read with the letter of the next column
            k, had = 0, None
            for j in range(80 * n):
                i = j % n
                k = T['tab'][k, g[i] | (m[i] << 4 if j else 0)]
                assert k >= 0
                ch = silent_chain(T, k, m[(i + 1) % n], m[(i + 2) % n]) if j > 1 else [(k, 0)]
                if had is None or i == 0:
                    if had is not None and had == now:
                        break
                    had, now = (now if j else None), []
                now.append(ch)
                k = ch[-1][0]
            assert len(had) == n
            pairs[t, r, d] = had
        return pairs[t, r, d]
    out = []

    def row(a, b, k, q, byte, low):
        x, y = a << 56 | b << 50 | int(k) << 25 | int(q), fl[a] << 56 | fl[b] << 50 | int(q) << 25 | int(k)
        if y < x:
            x, byte = y, (byte >> 6 & 1) << 7 | (byte >> 7) << 6 | (low if low is not None else fl[byte & 63])
        v = np.searchsorted(ed['key'], np.uint64(x))
        assert ed['key'][v] == np.uint64(x), 'no vertex'
        at = np.flatnonzero(ed['c'][first[v]:first[v + 1]] == byte)
        assert len(at) == 1, 'no row'
        out.append(first[v] + at[0])
    for t in range(X.shape[0]):
        for r in range(X.shape[1]):
            up, dn = chains(t, r, -1), chains(t, r, 1)
            for i in range(n):
                a, b, nx = int(c[t, r, i - 1]), int(c[t, r, i]), int(c[t, r, (i + 1) % n])
                k, q = up[i][0][0], dn[i][0][0]
                for k2, e in up[i][1:]:
                    row(a, b, k, q, 64 | e, e)
                    k = k2
                for q2, e in dn[i][1:]:
                    row(a, b, k, q, 128 | e, e)
                    q = q2
                row(a, b, k, q, nx | int(M[t, (r - 1) % X.shape[1], i]) << 6 | int(M[t, (r + 1) % X.shape[1], i]) << 7, None)
    return np.array(out)


@gpu
@pytest.mark.parametrize('name,tw', [('words', 0), ('words', 4), ('longer', 5), ('sea', 4), ('drop', 0), ('drop', 4), ('words_pruned', 0), ('drop_pruned', 0), ('words', -5), ('longer', -4), ('sea', -5), ('drop', -5), ('drop_pruned', -6), ('drop_pruned', -5)])
def test_everything_telescopes(problem, name, tw):
    import marked_lp as ML
    osc, wl, tables = problem
    T, ed = tables[name]
    op = ML.MarkedOp(ed, T, tw=tw, verbose=False)
    y = np.random.default_rng(1).normal(size=op.nv)
    r = op.residuals(y).double().cpu().numpy()
    assert len(r) == len(ed['c'])
    defects = 0
    drop = name.startswith('drop')
    assert (op.silent > 0) == drop
    for X in osc:
        total, cells = 0.0, 0
        for Z in images(X):
            Z = np.ascontiguousarray(Z)
            total += r[(rows_with_silent_steps if drop else row_numbers)(T, ed, Z)].sum()
            cells += Z.size
        chi = 8 * (2 * X.sum() - X.size)
        assert abs(total - (chi - y[0] * cells)) < 1e-4 * cells ** 0.5 + 1e-3, (name, tw, len(X), X.shape)
        defects += (X != np.roll(X, -2, 0)).sum()
    assert defects > 0
    if name.endswith('_pruned'):                            # every block that is left has all its images
        assert not op.missing.any()
