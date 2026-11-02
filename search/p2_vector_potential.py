"""Exact potential for the period-2 (s, 1) de Bruijn graph of p2_vector_maxmean.py.

With weights wt - 1 (wt = live cells at the centre over both phases, so a density-1/2 walk has
weight 0), let h(v) be the heaviest walk ending at the state v (h >= 0: the empty walk).  The
iteration h <- max(h, A (x) h - 1) is monotone and stops iff no cycle has positive weight, i.e. iff
the largest density is at most 1/2; its fixed point satisfies wt(e) + h(u) - h(v) <= 1 on every edge
u -> v, an exact integer certificate.  It is the transfer table of the twisted window |d| <= s + 1
with a single table on the cells d in [-(s+1), s] of both phases (twist.py, split = 2s + 2).
usage: python3 p2_vector_potential.py S [ITERS]      (run from search/; saves logs/p2_vector_pot_S.npz)"""
import sys
import time
import numpy as np

s = int(sys.argv[1])
ITERS = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
r = s + 1
L = 2 * r + 1
offs = sorted({di - s * dj for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)})
t0 = time.time()
w = np.arange(1 << L, dtype=np.int64)
cnt = sum((w >> (r + o)) & 1 for o in offs)
ctr = (w >> r) & 1
nxt = np.where(ctr == 1, (cnt == 2) | (cnt == 3), cnt == 3).astype(np.int64)
U, V = [], []
for c0 in (0, 1):
    for c1 in (0, 1):
        us = w[(ctr == c0) & (nxt == c1)]
        vs = w[(ctr == c1) & (nxt == c0)]
        U.append(np.repeat(us, len(vs))); V.append(np.tile(vs, len(us)))
U = np.concatenate(U); V = np.concatenate(V)
wt = ((U >> r) & 1) + ((V >> r) & 1)
mask = (1 << (L - 1)) - 1
src = (U & mask) | ((V & mask) << (L - 1))
dst = (U >> 1) | ((V >> 1) << (L - 1))
del U, V
print(f"s={s}: {len(src)} edges ({time.time() - t0:.0f}s)", flush=True)
order = np.argsort(dst, kind='stable')
src, dst, wt = src[order], dst[order], wt[order] - 1
starts = np.flatnonzero(np.r_[True, dst[1:] != dst[:-1]])
targets = dst[starts]
h = np.zeros(1 << (2 * (L - 1)), dtype=np.int64)
for n in range(1, ITERS + 1):
    best = np.maximum.reduceat(h[src] + wt, starts)
    grow = best > h[targets]
    if not grow.any():
        break
    h[targets[grow]] = best[grow]
    if n % 100 == 0:
        print(f"  n={n}: max h {h.max()}, {grow.sum()} states grew ({time.time() - t0:.0f}s)", flush=True)
else:
    sys.exit(f"no fixed point after {ITERS} iterations")
assert (wt + h[src] - h[dst] <= 0).all()
used = np.unique(np.r_[src, dst])
tight = int((wt + h[src] - h[dst] == 0).sum())
print(f"fixed point after {n - 1} iterations ({time.time() - t0:.0f}s): exact certificate, density <= 1/2", flush=True)
print(f"  h on {len(used)} used states: range {h[used].min()}..{h[used].max()}, "
      f"{len(np.unique(h[used]))} distinct values; tight edges {tight} of {len(src)}", flush=True)
np.savez_compressed(f"logs/p2_vector_pot_{s}.npz", states=used, h=h[used])
