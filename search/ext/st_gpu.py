"""General space-time box windows a x b x T (all orbits), GPU smoothed dual."""
import sys, time
sys.path.insert(0, '..')
import numpy as np
from lp3dcut import enum_window
from smooth_lp import index_terms
from smooth_gpu import SmoothGPU
a, b, T = map(int, sys.argv[1:4])
t0 = time.time()
pats = enum_window(a, b, T, partial=True)
val, terms = index_terms(pats, a, b, T)
print(f"window {a}x{b}x{T}: {len(pats)} patterns, vars {sum(t[2] for t in terms)} ({time.time()-t0:.0f}s)", flush=True)
del pats
S = SmoothGPU(val, terms)
ub, x = S.solve()
print(f"RESULT st {a}x{b}x{T}: upper bound {ub:.6f}", flush=True)
np.save(f"st_{a}{b}{T}.npy", x)
