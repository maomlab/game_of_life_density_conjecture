"""GPU smoothed-dual upper bounds for the general space-time LP on two-layer windows of
different shapes (see ../st_shapes.py).  The result is an approximate upper bound (floating point,
unverified enumeration), used to choose windows worth certifying.
usage: python3 shape_gpu.py "lower 4x4 / upper 3x3" [...]"""
import sys
import time
import numpy as np
sys.path.insert(0, "..")
from certlib import admissible_patterns, keys
from st_shapes import window, SHAPES, rect
from smooth_gpu import SmoothGPU

SHAPES = dict(SHAPES)
SHAPES["lower 4x4 / upper 3x4"] = (rect(range(-2, 2), range(-2, 2)), rect(range(-1, 2), range(-2, 2)))
SHAPES["lower 5x4 / upper 3x2"] = (rect(range(-2, 3), range(-2, 2)), rect(range(-1, 2), range(-1, 1)))

for name in sys.argv[1:]:
    t0 = time.time()
    lo, up = SHAPES[name]
    W, cons, terms = window(lo, up)
    pats = admissible_patterns(W, cons)
    idx = {q: k for k, q in enumerate(W)}
    val = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.float64)
    tt = []
    for d, sup in terms:
        k0 = keys(pats, W, sup, (0, 0, 0))
        k1 = keys(pats, W, sup, d)
        u, inv = np.unique(np.concatenate([k0, k1]), return_inverse=True)
        N = len(pats)
        tt.append((inv[:N].astype(np.int32), inv[N:].astype(np.int32), len(u)))
    print(f"{name}: |W|={len(W)} patterns={len(pats)} vars={sum(t[2] for t in tt)} "
          f"({time.time() - t0:.0f}s)", flush=True)
    S = SmoothGPU(val, tt)
    ub, x = S.solve(verbose=False)
    print(f"RESULT {name}: upper bound {ub:.6f} ({time.time() - t0:.0f}s)", flush=True)
