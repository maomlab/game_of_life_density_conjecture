"""The soft exchange and the ties of two and three generations, on real cycles of small tori (2026-12-27)."""
import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'search'))
import strip_soft_swap as Q  # noqa: E402
import strip_three_generations as G  # noqa: E402


def life(x):
    n = sum(np.roll(x, (a, b), (0, 1)) for a in (-1, 0, 1) for b in (-1, 0, 1)) - x
    return ((n == 3) | ((x == 1) & (n == 2))).astype(np.int8)


def cycles(count, seed=0):
    """cycles of random states of small tori, those of period > 2 first"""
    rng, out = np.random.default_rng(seed), []
    for _ in range(count):
        x = (rng.random((rng.integers(4, 9), rng.integers(4, 9))) < rng.uniform(0.2, 0.6)).astype(np.int8)
        seen, orbit = {}, []
        while x.tobytes() not in seen:
            seen[x.tobytes()] = len(orbit)
            orbit.append(x)
            x = life(x)
        out.append(orbit[seen[x.tobytes()]:])
    return sorted(out, key=lambda c: len(c) <= 2)


def blocks(gens, h, w):
    """all h x w blocks of the given generations at all places: (places, generations, h, w)"""
    return np.stack([np.stack([np.roll(g, (-a, -b), (0, 1)) for a in range(h) for b in range(w)], -1).reshape(-1, h, w) for g in gens], 1)


def test_windows():
    A = Q.windows3()
    assert len(A) == 94592
    p2 = Q.possible(A[:, 1], A[:, 0])
    assert p2.sum() == 44919 and len(np.unique(Q.classes_of(A)[0][p2])) == 3103


def test_real_cycles():
    ok = set(Q.code(Q.windows3().reshape(94592, -1)).tolist())
    cyc = cycles(400)
    assert sum(len(c) > 2 for c in cyc) >= 5
    slack = 0
    for c in cyc[:60]:
        p = len(c)
        T = np.concatenate([blocks([c[t], c[(t + 1) % p], c[(t + 2) % p]], 3, 3) for t in range(p)])
        pair, nxt = G.code(T[:, :2]), G.code(T[:, 1:])
        assert set(pair.tolist()) <= ok
        assert (np.sort(pair) == np.sort(nxt)).all()                                  # (x, y) and (y, z) have the same law
        assert (np.sort(G.code(T[:, 0])) == np.sort(G.code(T[:, 1]))).all()           # x and F(x) have the same law
        for m in (1, 2, 3):
            B = T[:, :, :2, :m]
            u, s = G.code(B[:, :2]), G.code(B[:, 1::-1])
            bad = (B[:, 2] != B[:, 0]).any((1, 2))
            for v in np.unique(np.r_[u, s]):
                assert (u == v).sum() <= (s == v).sum() + ((u == v) & bad).sum()       # the soft exchange
                slack += (u == v).sum() > (s == v).sum()
    assert slack > 0                                                                  # the plain exchange fails for some of them


@pytest.mark.parametrize('keep', [300, 3000])
def test_triples(keep):
    A = Q.windows3()[np.random.default_rng(1).permutation(94592)[:keep]]
    X, Y = Q.code(A[:, 0].reshape(keep, -1)), Q.code(A[:, 1].reshape(keep, -1))
    assert len(G.triples(A)) == sum((X == y).sum() for y in Y)
