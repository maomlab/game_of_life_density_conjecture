"""csrc/marked_carry.c: the lookups between two graphs, against numpy"""
import os
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'src')]
F3 = np.array([((e & 1) << 2) | (e & 2) | (e >> 2) for e in range(8)])
FL64 = np.array([F3[e & 7] | F3[e >> 3] << 3 for e in range(64)])


def pack(a, b, p, q):
    return a.astype(np.uint64) << np.uint64(56) | b.astype(np.uint64) << np.uint64(50) | p.astype(np.uint64) << np.uint64(25) | q.astype(np.uint64)


def test_vertices_under_vertices():
    """images that are there, images that are not, and both ends of the list; some lie upside down"""
    import marked_lp as ML
    rng = np.random.default_rng(1)
    for nold, n in ((1, 5), (63, 100), (64, 1000), (65, 1), (5000, 40000)):
        K, Kold = 400, 60
        old = rng.integers(0, Kold, K)
        a, b, p, q = (rng.integers(0, m, n) for m in (64, 64, K, K))
        x, y = pack(a, b, old[p], old[q]), pack(FL64[a], FL64[b], old[q], old[p])
        want = np.minimum(x, y)
        there = np.unique(np.concatenate([rng.choice(want, min(n, nold)), pack(*(rng.integers(0, m, nold) for m in (64, 64, Kold, Kold)))]))
        at, up, fl = ML.old_vertices(there, pack(a, b, p, q), old)
        i = np.minimum(np.searchsorted(there, want), len(there) - 1)
        assert np.array_equal(at, np.where(there[i] == want, i, -1)) and np.array_equal(up, y < x) and np.array_equal(fl, FL64)
        assert (at >= 0).any()


def test_rows_of_vertices():
    import marked_lp as ML
    rng = np.random.default_rng(2)
    deg = rng.integers(1, 65, 500).astype(np.uint16)
    first = np.concatenate([[0], np.cumsum(deg, dtype=np.int64)])
    c = np.concatenate([rng.choice(256, d, replace=False) for d in deg]).astype(np.uint8)
    v, byte = rng.integers(0, 500, 20000), rng.integers(0, 256, 20000)
    e = ML.places(deg, first, c, v, byte)
    want = [next((int(first[i]) + j for j in range(deg[i]) if c[first[i] + j] == b), -1) for i, b in zip(v, byte)]
    assert np.array_equal(e, want) and (e < 0).any() and (e >= 0).any()


def test_numbers_from_a_file(tmp_path):
    """near ones and far ones, in order and out of order, one and four bytes; places outside are an error"""
    import marked_graph as MG
    import pytest
    rng = np.random.default_rng(3)
    for dt in (np.uint8, np.int32):
        x = rng.integers(0, 200, 6000000).astype(dt)
        x.tofile(tmp_path / 'x')
        m = np.memmap(tmp_path / 'x', dtype=dt, mode='r')
        for at in (np.sort(rng.choice(len(x), 200000, replace=False)), rng.integers(0, len(x), 1000), np.array([0, len(x) - 1]), np.zeros(0, dtype=np.int64)):
            assert np.array_equal(MG.pick(m, at), x[at]) and MG.pick(m, at).dtype == dt
        with pytest.raises(AssertionError):
            MG.pick(m, np.array([3, len(x)]))
