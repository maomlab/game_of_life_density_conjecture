"""Exact largest density of period-2 histories invariant under a translation (s, 1), s >= 3.

A configuration with x(i + s, j + 1) = x(i, j) is determined by its row 0, and Life acts on that row
as a one-dimensional rule with neighbours at the offsets di - s*dj (|di|, |dj| <= 1), i.e. within
radius r = s + 1.  A pair (x, F(x)) with F^2(x) = x is then a bi-infinite word over pairs of bits
whose windows of length 2r + 1 satisfy the rule at their centre in both phases.  These words are the
walks in a de Bruijn graph (states: 2r consecutive cells in both phases; edges: valid windows,
weighted by the mean of the two phases at the centre), and the largest density is the maximal cycle
mean (Karp / max-plus).  With v_0 = 0 and v_{n+1} = max(v_n, A (x) v_n) (max-plus; v_n(i) = heaviest
walk of length at most n ending at state i), A^K (x) v_n <= v_{n+K}, so by the max-plus
Collatz-Wielandt bound the maximal cycle mean is at most max_i (v_{n+K}(i) - v_n(i)) / K, a rigorous
upper bound; max_i v_n(i) / n is an estimate.  The torus searches give lower bounds.
usage: python3 p2_vector_maxmean.py S [ITERS]      (run from search/)"""
import sys
import time
import numpy as np

s = int(sys.argv[1])
ITERS = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
r = s + 1
L = 2 * r + 1                                  # window length; bit c of a phase word = cell c - r
offs = sorted({di - s * dj for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)})
assert len(offs) == 8 and max(abs(o) for o in offs) == r
t0 = time.time()
w = np.arange(1 << L, dtype=np.int64)
cnt = sum((w >> (r + o)) & 1 for o in offs)
ctr = (w >> r) & 1
nxt = np.where(ctr == 1, (cnt == 2) | (cnt == 3), cnt == 3).astype(np.int64)   # F at the centre
# valid edges: pairs (u, v) of phase windows with F(u)(centre) = v(centre) and F(v)(centre) = u(centre)
U, V = [], []
for c0 in (0, 1):
    for c1 in (0, 1):
        us = w[(ctr == c0) & (nxt == c1)]       # phase-0 windows with centre c0 whose successor is c1
        vs = w[(ctr == c1) & (nxt == c0)]
        U.append(np.repeat(us, len(vs))); V.append(np.tile(vs, len(us)))
U = np.concatenate(U); V = np.concatenate(V)
wt = ((U >> r) & 1) + ((V >> r) & 1)           # live cells at the centre, both phases (density = wt / 2)
mask = (1 << (L - 1)) - 1
src = (U & mask) | ((V & mask) << (L - 1))      # cells 0 .. L-2 of both phases
dst = (U >> 1) | ((V >> 1) << (L - 1))          # cells 1 .. L-1 of both phases
print(f"s={s}: offsets {offs}, {len(U)} edges ({time.time() - t0:.0f}s)", flush=True)
order = np.argsort(dst, kind='stable')
src, dst, wt = src[order], dst[order], wt[order]
starts = np.flatnonzero(np.r_[True, dst[1:] != dst[:-1]])
targets = dst[starts]
nst = 1 << (2 * (L - 1))
K = 120                                         # smooths the periods of the strongly connected parts
v = np.zeros(nst, dtype=np.int64)
hist = {}
for n in range(1, ITERS + 1):
    cand = v[src] + wt
    new = v.copy()
    new[targets] = np.maximum(new[targets], np.maximum.reduceat(cand, starts))
    v = new
    if n % K == 0:
        hist[n] = v.copy()
        if n - K in hist:
            up = (v - hist[n - K]).max() / (2 * K)
            print(f"  n={n}: estimate {v.max() / (2 * n):.6f}, max density <= {up:.6f} ({time.time() - t0:.0f}s)",
                  flush=True)
            del hist[n - K]
