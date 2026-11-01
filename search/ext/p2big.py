"""Period-2 average-density LP on larger pair windows, via the GPU smoothed dual."""
import sys, time
sys.path.insert(0, '..')
import numpy as np
from certlib import keys
from incenum import enumerate_admissible
from p2avg_lp import setup
from smooth_gpu import SmoothGPU

def index_terms_W(pats, W, terms, val):
    out = []
    N = len(pats)
    for d, pts in terms:
        k1 = keys(pats, W, pts, d); k0 = keys(pats, W, pts, (0, 0, 0))
        u, inv = np.unique(np.concatenate([k0, k1]), return_inverse=True)
        out.append((inv[:N].astype(np.int32), inv[N:].astype(np.int32), len(u)))
    return out

if __name__ == "__main__":
    k, l = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    W, cons, terms = setup(k, l)
    pats = enumerate_admissible(W, cons)
    idx = {q: i for i, q in enumerate(W)}
    val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.float64)
    T = index_terms_W(pats, W, terms, val)
    print(f"p2 avg window {k}x{l}: {len(pats)} patterns, vars {sum(t[2] for t in T)} ({time.time()-t0:.0f}s)", flush=True)
    del pats
    S = SmoothGPU(val, T)
    ub, x = S.solve()
    print(f"RESULT p2avg {k}x{l}: upper bound {ub:.6f}", flush=True)
    np.save(f"p2avg_{k}{l}.npy", x)
