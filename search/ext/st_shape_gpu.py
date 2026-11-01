"""All-periods LP (no wrap-around) on two-generation windows with thin shapes: lower generation on
a 3 x h0 block, upper generation on a 3 x h1 block (st_shapes.window), GPU smoothed dual.
Objective: the upper origin (as st_round.py); transfers e1, e2, e3.
usage: [DEVICE=cpu] python3 st_shape_gpu.py h0 h1        (run from search/ext)"""
import os
import sys
import time
sys.path.insert(0, '..')
import numpy as np
from st_shapes import window, rect
from incenum import enumerate_admissible
from smooth_gpu import SmoothGPU
from p2big import index_terms_W


def centred(w, h):
    return rect(range(-((w - 1) // 2), w // 2 + 1), range(-((h - 1) // 2), h // 2 + 1))


if __name__ == '__main__':
    h0, h1 = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    W, cons, terms = window(centred(3, h0), centred(3, h1))
    pats = enumerate_admissible(W, cons)
    idx = {q: i for i, q in enumerate(W)}
    val = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.float64)
    T = index_terms_W(pats, W, terms, val)
    print(f"all periods, lower 3x{h0} / upper 3x{h1}: |W|={len(W)} {len(pats)} patterns, "
          f"vars {sum(t[2] for t in T)} ({time.time() - t0:.0f}s)", flush=True)
    del pats
    ub, x = SmoothGPU(val, T, device=os.environ.get('DEVICE', 'mps')).solve()
    np.save(f"../logs/st_shape_{h0}{h1}_gpu.npy", x)
    print(f"RESULT st_shape lower 3x{h0}/upper 3x{h1}: upper bound {ub:.6f}", flush=True)
