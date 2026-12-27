"""csrc/lift_mu.c: the multipliers of a round on the rows of the split table, against the definition (2026-12-26)."""
import ctypes
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "search"), str(ROOT / "src")]


def test_against_the_definition():
    import strip_implicit_lp as L
    g = np.random.default_rng(3)
    n0, n1, steps = 30, 70, 3
    lets0 = [np.sort(g.choice(64, g.integers(1, 9), replace=False)) for _ in range(n0)]
    mu0 = [np.where(g.random(len(x)) < 0.3, 0, g.random(len(x))).astype(np.float32) for x in lets0]
    maps = np.stack([np.arange(64)] + [g.permutation(64) for _ in range(3)]).astype(np.uint8)
    im, el = g.integers(-1, n0, n1), g.integers(0, 4, n1)
    lets, dst = [], []
    for v in range(n1):                                      # some letters of the image (under the symmetry), some that it does not have
        inv = np.argsort(maps[el[v]])
        have = inv[lets0[im[v]]] if im[v] >= 0 else np.zeros(0, dtype=int)
        x = np.unique(np.concatenate([have, g.integers(0, 64, 2)]))
        lets.append(x), dst.append(g.integers(0, n1, len(x)))
    P = np.zeros((n1, 64))
    for v in range(n1):
        if im[v] >= 0 and mu0[im[v]].sum() > 0:
            old = dict(zip(lets0[im[v]].tolist(), (mu0[im[v]] / mu0[im[v]].astype(float).sum()).tolist()))
            for c in lets[v]:
                P[v, c] = old.get(int(maps[el[v], c]), 0)
    pi = np.array([mu0[i].astype(float).sum() / (im == i).sum() if i >= 0 else 0 for i in im])
    for _ in range(steps):
        new = np.zeros(n1)
        for v in range(n1):
            np.add.at(new, dst[v], pi[v] * P[v, lets[v]])
        pi = new
    want = np.concatenate([pi[v] * P[v, lets[v]] for v in range(n1)])
    cat = lambda x, t: np.concatenate(x).astype(t)   # noqa: E731
    args = [np.array([len(x) for x in lets0], dtype=np.uint8), cat(lets0, np.uint8), cat(mu0, np.float32)], \
        [im.astype(np.int64), el.astype(np.uint8), maps, np.array([len(x) for x in lets], dtype=np.uint8), cat(lets, np.uint8), cat(dst, np.int32)]
    p = lambda x: x.ctypes.data_as(ctypes.c_void_p)   # noqa: E731
    f, out = ctypes.CDLL(L.binary("lift_mu", shared=True)).lift_mu, np.zeros(len(want), dtype=np.float32)
    f.restype = ctypes.c_double
    got = f(ctypes.c_int64(n0), *map(p, args[0]), ctypes.c_int64(n1), *map(p, args[1]), steps, p(out))
    assert abs(got - pi.sum()) < 1e-6 and np.allclose(out, want, atol=1e-6) and want.max() > 0.01
    args[0][1][:2] = args[0][1][1::-1]                       # letters out of order are refused
    args[0][0][0] = max(args[0][0][0], 2)
    assert len(lets0[0]) < 2 or f(ctypes.c_int64(n0), *map(p, args[0]), ctypes.c_int64(n1), *map(p, args[1]), steps, p(out)) == -1
