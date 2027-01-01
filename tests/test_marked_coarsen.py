"""Merging states of marked tables (search/marked_coarsen.py), with silent steps: the graph and a circulation go to the merged table, nothing is lost."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
pytest.importorskip('torch')
from test_marked_strips import problem   # noqa: E402, F401


def circulation(ed, rng, walks=60, steps=4000):
    """multipliers of closed walks: what goes into a vertex goes out"""
    first, dst = np.concatenate([[0], np.cumsum(ed['deg'], dtype=np.int64)]), ed['dst'] & 0x7FFFFFFF
    mu = np.zeros(len(dst))
    for _ in range(walks):
        v, seen, path = int(rng.integers(len(ed['deg']))), {}, []
        for _ in range(steps):
            if v in seen:                                    # the walk came back: this cycle, once
                mu[path[seen[v]:]] += rng.random()
                break
            seen[v] = len(path)
            e = int(rng.integers(first[v], first[v + 1]))
            path.append(e)
            v = int(dst[e])
    return mu


def net(ed, mu):
    src, dst = np.repeat(np.arange(len(ed['deg'])), ed['deg']), ed['dst'] & 0x7FFFFFFF
    return np.bincount(src, mu, len(ed['deg'])) - np.bincount(dst, mu, len(ed['deg']))


@pytest.mark.parametrize('name', ['longer', 'drop'])            # 'words' has no two states with the same steps
def test_a_circulation_goes_along(problem, name, tmp_path):   # noqa: F811
    import marked_coarsen as MC
    import marked_graph as MG
    rng, T, g = np.random.default_rng(4), dict(problem[2][name][0]), str(tmp_path / 'g')
    T.pop('flip', None)
    MG.build(T, problem[1], g, 22)
    ed, K = MG.load(g), len(T['tab'])
    mu = circulation(ed, rng)
    assert mu.sum() > 1 and np.abs(net(ed, mu)).max() < 1e-9
    sv = MG.flip_map(T['tab'].astype(np.int64))
    phi = rng.normal(size=(K, 64))
    phi = (phi - phi[sv][:, MG.FLIP64]) / 2
    m = rng.random((K, 64))
    m = m + m[sv][:, MG.FLIP64]
    none = MC.merge(T, m / m.sum(), phi, np.full(K, 2.0), 1.0, 0.0, 3)
    assert len(none[0]['tab']) == K                          # nothing is worth it at the price 0
    T2, phi2, at = MC.merge(T, m / m.sum(), phi, np.full(K, 2.0), 1.0, 1e9, 9)
    K2 = len(T2['tab'])
    assert K2 < K and at[0] == 0
    # the merged table does what the old one did, letter by letter
    ok = T['tab'] >= 0
    assert np.array_equal(T2['tab'][at] >= 0, ok) and np.array_equal(T2['tab'][at][ok], at[T['tab'][ok]])
    MG.build(T2, problem[1], str(tmp_path / 'n'), 22)
    e2 = MG.load(str(tmp_path / 'n'))
    Z = dict(h=rng.normal(size=len(ed['key'])), mu=mu, key=ed['key'], eta=0.5)

    class Point(dict):
        files = list(Z)
    N = MC.carry(ed, Point(Z), e2, phi2, at)
    mu2 = MG.per_row(N, len(e2['c']))
    assert abs(mu2.sum() - mu.sum()) < 1e-4 * mu.sum() and np.abs(net(e2, mu2.astype(float))).max() < 1e-4 * mu.sum()
    # the same mass on every window (up to the flip), which is what the value of the multipliers is made of
    src, s2 = np.repeat(np.arange(len(ed['deg'])), ed['deg']), np.repeat(np.arange(len(e2['deg'])), e2['deg'])
    f3 = np.array([((e & 1) << 2) | (e & 2) | (e >> 2) for e in range(8)])
    f6 = np.array([f3[e & 7] | f3[e >> 3] << 3 for e in range(64)])

    def windows(E, s, w):
        a, b = ((E['key'][s].astype(np.uint64) >> np.uint64(q) & np.uint64(63)).astype(np.int64) for q in (56, 50))
        i = np.minimum(a << 6 | b, f6[a] << 6 | f6[b])
        return np.bincount(i, w, 4096)
    assert np.abs(windows(ed, src, mu) - windows(e2, s2, mu2)).max() < 1e-4 * mu.sum()


@pytest.mark.parametrize('name', ['longer', 'drop'])
def test_a_merge_without_the_other_rows(problem, name, tmp_path):   # noqa: F811
    """SPARSE_MERGE=1: vertices, h, blocks and multipliers are those of the merged graph built in full, the split sees the same masses, and what splitting a state costs is about the same (the same if nothing is merged)"""
    import subprocess
    import marked_coarsen as MC
    import marked_graph as MG
    import marked_lp as ML
    rng, T, g, full = np.random.default_rng(5), dict(problem[2][name][0]), str(tmp_path / 'g'), str(tmp_path / 'n')
    T.pop('flip', None)
    MG.build_pruned(T, problem[1], g, 22)
    ed, od, K = MG.load(g), MG.view(g), len(T['tab'])
    sv = MG.flip_map(T['tab'].astype(np.int64))
    phi, m = rng.normal(size=(K, 64)), rng.random((K, 64))
    phi, m = (phi - phi[sv][:, MG.FLIP64]) / 2, m + m[sv][:, MG.FLIP64]
    mu = circulation(ed, rng).astype(np.float32)

    class Point(dict):
        files = ('h', 'mu_at', 'mu_val', 'key', 'eta')
    at_ = np.flatnonzero(mu)
    Z = Point(h=rng.normal(size=len(ed['key'])), mu_at=at_, mu_val=mu[at_], key=ed['key'], eta=0.5)
    defect = lambda *a: subprocess.run([MG.binary('marked_defect'), *a], check=True)     # noqa: E731
    for price in (0.0, 1e9):
        T2, phi2, at = MC.merge(T, m / m.sum(), phi, np.full(K, 2.0), 1.0, price, 9)
        K2 = len(T2['tab'])
        assert (K2 == K) == (price == 0)
        new = str(tmp_path / f's{K2}m')
        S = MC.sparse(od, Z, T2, phi2, at, new, problem[1])
        MG.build_pruned(T2, problem[1], full, 22)
        e2, es = MG.load(full), MG.load(new)
        N = MC.carry(ed, Z, e2, phi2, at)
        i = np.searchsorted(e2['key'], es['key'])            # every image is a vertex of the merged graph
        assert np.array_equal(e2['key'][i], es['key']) and np.array_equal(S['h'], N['h'][i]) and np.array_equal(e2['blk'][i], es['blk'])
        assert price or len(i) == len(e2['key'])
        rows, want = np.repeat(np.arange(len(es['deg'])), es['deg']), MG.per_row(N, len(e2['c']))
        e = ML.places(e2['deg'], np.concatenate([[0], np.cumsum(e2['deg'], dtype=np.int64)]), e2['c'], i[rows], es['c'])
        assert (e >= 0).all() and np.array_equal(i[es['dst']], e2['dst'][e] & 0x7FFFFFFF) and abs(want.sum() - S['mu_val'].sum()) < 1e-3
        assert np.abs(want[e] - S['mu_val']).max() < 1e-4 * mu.sum()
        o = np.argsort(e)                                    # inside a vertex the two graphs may have their rows in different orders
        assert (np.diff(e[o]) > 0).all() and np.array_equal(rows[o], rows)
        print('rows in another order', int((o != np.arange(len(o))).sum()), 'of', len(o))
        MG.write_lists(str(tmp_path / 'a'), e[o], S['mu_val'][o])
        MG.write_lists(str(tmp_path / 'b'), S['mu_at'], S['mu_val'])
        defect(full, str(tmp_path / 'a'), str(tmp_path / 'A'))
        defect(new, str(tmp_path / 'b'), str(tmp_path / 'B'))
        assert np.array_equal(np.fromfile(tmp_path / 'A.ctx', dtype=np.int64), np.fromfile(tmp_path / 'B.ctx', dtype=np.int64))
        assert np.abs(np.fromfile(tmp_path / 'A.m') - np.fromfile(tmp_path / 'B.m')).max() < 1e-4 * mu.sum()
        rng.integers(0, 3, 64 * K2).astype(np.uint8).tofile(tmp_path / 'lab')
        defect(full, str(tmp_path / 'lab'), str(tmp_path / 'A'), 'count')
        defect(g, str(tmp_path / 'lab'), str(tmp_path / 'B'), 'count', new + '.map')
        a, b = (np.fromfile(tmp_path / x, dtype=np.int64) for x in 'AB')
        assert len(a) == len(b) == K2 and a.sum() > 0 and (b <= a).all() and b.sum() > 0.7 * a.sum(), (a.sum(), b.sum())
        assert price or np.array_equal(a, b)
        print(name, price, 'cost', a.sum(), b.sum(), 'rows', len(e2['c']), np.fromfile(new + '.rows', dtype=np.int64))


@pytest.mark.parametrize('name', ['longer', 'drop'])
def test_constants_between_members_are_free(problem, name, tmp_path):   # noqa: F811
    """OFFSETS=1: a point of the merged table is spread over the old one with a constant for every state, phi(j, g) = p(at(j), g) + a(j) - a(step(j, g)), h(v) = H + a(k) + a(q).  The merge finds the constants, merges
    all that can be merged at no cost, and every row, silent steps included, has the residual it had.  Without OFFSETS the same merges look expensive"""
    import marked_coarsen as MC
    import marked_graph as MG
    import marked_lp as ML
    from test_marked_split import steps
    rng, T, g = np.random.default_rng(6), dict(problem[2][name][0]), str(tmp_path / 'g')
    T.pop('flip', None)
    MG.build(T, problem[1], g, 22)
    ed, K = MG.load(g), len(T['tab'])
    sv, ok = MG.flip_map(T['tab'].astype(np.int64)), T['tab'] >= 0
    m = rng.random((K, 64)) * (rng.random((K, 64)) < 0.7)    # some letters without mass
    m = np.where(ok, m + m[sv][:, MG.FLIP64], 0)
    m, one = m / m.sum(), np.full(K, 2.0)
    T2, _, at = MC.merge(T, m, np.zeros((K, 64)), one, 1.0, 1e9, 9)
    K2, s2 = len(T2['tab']), MG.flip_map(T2['tab'].astype(np.int64))
    p, a = rng.normal(size=(K2, 64)), rng.normal(size=K)
    p, a = (p - p[s2][:, MG.FLIP64]) / 2, (a - a[sv]) / 2
    phi = np.where(ok, p[at] - a[np.maximum(T['tab'], 0)] + a[:, None], 0)
    assert np.abs(phi + phi[sv][:, MG.FLIP64]).max() < 1e-12
    MG.build(T2, problem[1], str(tmp_path / 'n'), 22)
    e2 = MG.load(str(tmp_path / 'n'))
    im = ML.old_vertices(e2['key'], ed['key'], at)[0]
    k, q = ((ed['key'].astype(np.uint64) >> np.uint64(s) & np.uint64(0x1FFFFFF)).astype(np.int64) for s in (25, 0))
    h = rng.normal(size=len(e2['key']))[im] + a[k] + a[q]
    price = 1e-3                                            # the constants come from averages by turns: good to some 1e-4
    assert len(MC.merge(T, m, phi, one, 1.0, price, 9)[0]['tab']) > K2
    off = np.zeros(K)
    T3, phi3, at3 = MC.merge(T, m, phi, one, 1.0, price, 9, np.inf, off)
    assert len(T3['tab']) == K2 and np.array_equal(T3['tab'], T2['tab']) and np.array_equal(at3, at) and np.abs(off + off[sv]).max() < 1e-9 and np.abs(off).max() > 0.1

    class Point(dict):
        files = ('h', 'mu_at', 'mu_val', 'key', 'eta')
    Z = Point(h=h, mu_at=np.array([0]), mu_val=np.array([1], dtype=np.float32), key=ed['key'], eta=0.5)
    N = MC.carry(ed, MC.Moved(Z, ed['key'], off, piece=1000), e2, phi3, at3)
    was, now, some = [], [], np.random.default_rng(1)
    for v, d, *pairs, _ in steps(ed, T)[0]:
        pairs = [x for x in pairs if x is not None]
        was.append(h[d] - h[v] + sum(phi[x] for x in pairs))
        now.append(N['h'][im[d]] - N['h'][im[v]] + sum(phi3[at3[x[0]], x[1]] for x in pairs))
    assert len(was) == len(ed['c']) and np.std(was) > 0.1 and np.abs(np.array(was) - now).max() < 0.02
    print('largest change of a row', np.abs(np.array(was) - now).max(), 'spread', np.std(was))
    assert name != 'drop' or min(len([x for x in r[2:4] if x is not None]) for r in steps(ed, T)[0]) == 1
    # by share: the price at which a tenth of the rows goes is about 0 with the constants taken out
    assert MC.price_of(T, m, phi, one, 0.1, np.inf, np.zeros(K)) < 1e-4 < 0.01 < MC.price_of(T, m, phi, one, 0.1)


@pytest.mark.parametrize('name', ['longer', 'drop'])
def test_a_share_of_the_rows_must_go(problem, name):   # noqa: F811
    """FREE: the price for a share of the rows frees about this share with the weights of the point, more for a larger share, and the families that cost least go first"""
    import marked_coarsen as MC
    import marked_graph as MG
    rng, T = np.random.default_rng(7), dict(problem[2][name][0])
    T.pop('flip', None)
    K = len(T['tab'])
    sv = MG.flip_map(T['tab'].astype(np.int64))
    phi, m, rows = rng.normal(size=(K, 64)), rng.random((K, 64)) * (rng.random((K, 1)) < 0.5), rng.random(K) + 0.1
    phi, m, rows = (phi - phi[sv][:, MG.FLIP64]) / 2, m + m[sv][:, MG.FLIP64], rows + rows[sv]
    gone, paid = [], []
    for share in (0.02, 0.1, 0.3):
        value = MC.price_of(T, m / m.sum(), phi, rows, share)
        T2, _, at = MC.merge(T, m / m.sum(), phi, rows, value, 1.0, 1)
        kept = np.zeros(len(T2['tab']))
        np.maximum.at(kept, at, rows)
        gone.append(1 - kept.sum() / rows.sum())
        paid.append(value)
    print(name, K, 'states', gone, paid)
    assert gone == sorted(gone) and paid == sorted(paid) and gone[-1] > gone[0]
