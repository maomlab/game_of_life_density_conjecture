"""Period-2 LP on pair windows whose two phases have different shapes (phase 0 on w0 x h0,
phase 1 on w1 x h1, both centred), GPU smoothed dual.  Constraints: phase 0 -> phase 1 and the
wrap phase 1 -> phase 0, partial at the boundary (as p2avg_lp.py); objective: average of the
origin over the two phases; transfers e1, e2 on all points whose translate stays in the window.
usage: python3 p2shape_gpu.py w0 h0 w1 h1     (run from search/ext)"""
import sys
import time
sys.path.insert(0, '..')
import numpy as np
from certlib import keys, admissible_patterns, OFFSETS
from incenum import enumerate_admissible
from smooth_gpu import SmoothGPU
from p2big import index_terms_W


def block(w, h):
    xs = range(-((w - 1) // 2), w // 2 + 1)
    ys = range(-((h - 1) // 2), h // 2 + 1)
    return [(i, j) for j in ys for i in xs]


def setup(w0, h0, w1, h1):
    W = [(i, j, 0) for (i, j) in block(w0, h0)] + [(i, j, 1) for (i, j) in block(w1, h1)]
    Ws = set(W)
    cons = []
    for (i, j, t) in W:
        if (i, j, 1 - t) not in Ws:
            continue
        vis = [o for o in OFFSETS if (i + o[0], j + o[1], t) in Ws]
        cons.append(('life' if t == 0 else 'lifew', (i, j, t), vis))
    terms = []
    for d in [(1, 0, 0), (0, 1, 0)]:
        pts = [q for q in W if (q[0] + d[0], q[1] + d[1], q[2]) in Ws]
        terms.append((d, pts))
    return W, cons, terms


if __name__ == '__main__':
    w0, h0, w1, h1 = map(int, sys.argv[1:5])
    t0 = time.time()
    W, cons, terms = setup(w0, h0, w1, h1)
    pats = enumerate_admissible(W, cons)
    idx = {q: i for i, q in enumerate(W)}
    val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.float64)
    T = index_terms_W(pats, W, terms, val)
    print(f"p2 shape {w0}x{h0} / {w1}x{h1}: |W|={len(W)} {len(pats)} patterns, "
          f"vars {sum(t[2] for t in T)} ({time.time() - t0:.0f}s)", flush=True)
    del pats
    ub, x = SmoothGPU(val, T).solve()
    print(f"RESULT p2shape {w0}x{h0}/{w1}x{h1}: upper bound {ub:.6f}", flush=True)
