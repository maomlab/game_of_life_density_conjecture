"""Blocks of three generations in the plane (search/triple_sat.py)."""
import os
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'search'))


def life(X):
    n = sum(X[1 + i:X.shape[0] - 1 + i, 1 + j:X.shape[1] - 1 + j] for i in (-1, 0, 1) for j in (-1, 0, 1)) - X[1:-1, 1:-1]
    return ((n == 3) | ((X[1:-1, 1:-1] == 1) & (n == 2))).astype(int)


def number(B):
    return sum(int(v) << i for i, v in enumerate(B.ravel()))


def test_blocks_of_patches_exist():
    import triple_sat as TS
    rng = np.random.default_rng(0)
    b, strips = [], []
    for _ in range(200):
        X = (rng.random((7, 11)) < rng.uniform(.2, .6)).astype(int)
        Y = life(X)
        Z = life(Y)
        b.append(number(X[2:5, 2:5]) | number(Y[1:4, 1:4]) << 9 | number(Z[:, :3]) << 18)
        strips.append(np.stack([X[2:5, 2:9], Y[1:4, 1:8], Z]))
    assert TS.exists(b).all()
    s, v = TS.strip_solver(7)
    assert all(s.solve(assumptions=[int(q) if on else -int(q) for q, on in zip(v.ravel(), w.ravel())]) for w in strips)
    im = np.stack([TS.image(g, np.array(b)) for g in TS.D4])
    assert TS.exists(im.ravel()).all() and len(np.unique(im[:, 0])) in (1, 2, 4, 8)


def test_windows_against_every_ring():
    """a window (x, y) exists if one of the 2^16 rings of cells around x makes y"""
    import marked_check as MC
    import triple_sat as TS
    ring = [k for k in range(25) if not (1 <= k // 5 <= 3 and 1 <= k % 5 <= 3)]
    g = np.zeros((1 << 16, 5, 5), dtype=np.int8)
    for i, k in enumerate(ring):
        g[:, k // 5, k % 5] = np.arange(1 << 16) >> i & 1
    near = MC.read_windows('all').astype(bool)
    w = np.random.default_rng(1).integers(0, 1 << 18, 400)
    found = np.zeros(len(w), dtype=bool)
    for q, b in enumerate(w.tolist()):
        for i in range(9):
            g[:, 1 + i // 3, 1 + i % 3] = b >> i & 1
        ok = np.ones(1 << 16, dtype=bool)
        for i in range(9):
            r, c = i // 3, i % 3
            n = g[:, r:r + 3, c:c + 3].sum((1, 2)) - g[:, r + 1, c + 1]
            ok &= ((n == 3) | ((g[:, r + 1, c + 1] == 1) & (n == 2))) == (b >> (9 + i) & 1)
        found[q] = ok.any()
    assert (TS.exists(w, 2) == found).all() and 0 < found.sum() < len(w)
    assert not (found & ~near[w]).any() and (near[w] & ~found).any()       # the list of the 94 592 is a little too large
