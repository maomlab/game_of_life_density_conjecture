"""Radius-R injection of the stator S (live in both phases) into the always-dead cells D, on every
period-2 orbit of every twisted torus <(a,0),(s,b)> with NMIN <= N <= NMAX cells (torus/p2dump).
Matching on the N x N supercell (a periodic cover; a matching on the torus lifts to it, so a failure
here is a failure on the torus).  Reports the least R for each orbit and every orbit with R > 1.
usage (from search/torus): [STILL=1] python3 hall_tori.py NMIN NMAX   (STILL=1: still lifes)
Results (2026-11-05): radius <= 1 for all 4 646 period-2 orbits on tori with 3..20 cells and all
26 100 still lifes on them (`logs/hall_tori_*.log`)."""
import subprocess, sys, os
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
sys.path.insert(0, "."); from bg_defects import torus_to_square, step

nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
lat = []
for ln in open('cycles_1_30.log'):
    if ln.startswith('lattice'):
        v = dict(kv.split('=') for kv in ln.split()[1:5])
        if nmin <= int(v['N']) <= nmax:
            lat.append((int(v['a']), int(v['b']), int(v['s'])))

def least_radius(g0, g1):
    N = g0.shape[0]
    S = np.argwhere((g0 == 1) & (g1 == 1)); D = (g0 == 0) & (g1 == 0)
    if len(S) == 0:
        return 0
    did = -np.ones((N, N), dtype=np.int64); did[D] = np.arange(int(D.sum()))
    for R in range(1, N):
        rows, cols = [], []
        for n, (y, x) in enumerate(S):
            for dy in range(-R, R + 1):
                for dx in range(-R, R + 1):
                    k = did[(y + dy) % N, (x + dx) % N]
                    if k >= 0:
                        rows.append(n); cols.append(k)
        G = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(S), int(D.sum())))
        if (maximum_bipartite_matching(G, perm_type='column') >= 0).sum() == len(S):
            return R
    return None

hist, worst, n_orb = Counter(), [], 0
for a, b, s in lat:
    out = subprocess.run(['./p2dump', str(a), str(b), str(s)], capture_output=True, text=True, env=os.environ).stdout
    for ln in out.splitlines():
        if not ln.startswith('P2'):
            continue
        _, a_, b_, s_, x, y = ln.split()
        g0 = torus_to_square(a, b, s, int(x)); g1 = torus_to_square(a, b, s, int(y))
        assert (step(g0) == g1).all() and (step(g1) == g0).all()
        R = least_radius(g0, g1)
        n_orb += 1
        dens = Fraction(int(g0.sum() + g1.sum()), 2 * g0.size)
        hist[(R, dens == Fraction(1, 2))] += 1
        if R is None or R > 1:
            worst.append((R, a, b, s, x, y, dens))
print(f"tori with {nmin}..{nmax} cells: {len(lat)} lattices, {n_orb} {'still lifes' if os.environ.get('STILL') else 'period-2 orbits'}")
for (R, half), c in sorted(hist.items(), key=lambda t: (t[0][0] or 99, t[0][1])):
    print(f"  least radius {R}: {c} orbits{' (density 1/2)' if half else ''}")
for w in sorted(worst, key=lambda t: -(t[0] or 99))[:10]:
    print("  radius", w[0], "torus", w[1:4], "x", w[4], "y", w[5], "density", w[6])
