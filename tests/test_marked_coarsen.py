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
