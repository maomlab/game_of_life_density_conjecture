"""p2_forbid.py for windows beyond interior-point solvers: the period-2 average LP on a cols x rows
pair window with the mixed window patterns of the given period-2 orbits removed, solved by the
entropy-smoothed dual (ext/smooth_gpu.py, DEVICE=cpu by default).  The result is an upper bound for
the restricted LP value.
usage: [DEVICE=cpu] python3 p2_forbid_gpu.py COLS ROWS IDS      (IDS = comma-separated orbit ids)"""
import os
import sys
import time
import numpy as np
sys.path.insert(0, 'ext')
from incenum import enumerate_admissible
from p2avg_lp import setup
from p2big import index_terms_W
from smooth_gpu import SmoothGPU
from p2_coboundary import orbits, unfold, life, offsets

k, l = int(sys.argv[1]), int(sys.argv[2])
ids = [int(t) for t in sys.argv[3].split(',')] if len(sys.argv) > 3 else []
t0 = time.time()
W, cons, terms = setup(k, l)
pats = enumerate_admissible(W, cons)
half = k * l
mask = (1 << half) - 1
mixed = ((pats & mask) != (pats >> half)) & (((pats & mask) ^ (pats >> half)) != mask)
syms = offsets(k, l)
orbs = list(orbits(32, periods=(2,)))
forb = set()
for oid in ids:
    a, b, s, xx = orbs[oid]
    Z0 = unfold(a, b, s, xx, 48); Z1 = life(Z0)
    vy, vx = np.mgrid[0:b, 0:a]; vy = vy.ravel() + 8; vx = vx.ravel() + 8
    for Za, Zb in ((Z0, Z1), (Z1, Z0)):
        for off in syms:
            yy = vy[:, None] + off[None, :, 1]; xs = vx[:, None] + off[None, :, 0]
            P = np.concatenate([Za[yy, xs], Zb[yy, xs]], axis=1).astype(np.int64)
            forb |= set((P << np.arange(2 * half, dtype=np.int64)).sum(axis=1).tolist())
drop = np.isin(pats, np.array(sorted(forb), dtype=np.int64)) & mixed
pats = pats[~drop]
idx = {q: i for i, q in enumerate(W)}
val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.float64)
T = index_terms_W(pats, W, terms, val)
print(f"{k}x{l}: forbid mixed windows of orbits {ids}: {int(drop.sum())} patterns removed, "
      f"{len(pats)} left ({time.time() - t0:.0f}s)", flush=True)
del pats
ub, x = SmoothGPU(val, T, device=os.environ.get('DEVICE', 'cpu')).solve()
print(f"RESULT {k}x{l} forbid {ids}: upper bound {ub:.6f}", flush=True)
