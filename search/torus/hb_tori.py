"""The half-boundary transport conjecture HB on every period-2 orbit of every twisted torus
<(a,0),(s,b)> with NMIN <= N <= NMAX cells (torus/p2dump; ROADMAP track B, 2026-11-26).

HB(c): every stator sends one unit to the always-dead cells along orthogonal grid edges, at most c
per edge, each dead cell absorbing at most one (max-flow on the N x N supercell, a periodic cover).
Equivalent (max-flow min-cut) to #S(Q) - #D(Q) <= c * (orthogonal edges leaving Q) for all Q.
Reports, per orbit, the least c in steps of 1/Q (Q = 8), the histogram, and every orbit above 1/2.
usage (from search/torus): [STILL=1] python3 hb_tori.py NMIN NMAX"""
import subprocess, sys, os
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
sys.path.insert(0, "."); from bg_defects import torus_to_square, step
sys.path.insert(0, ".."); from hb_p2_data_rule import p2dump_cached   # noqa: E402  (cached p2dump output)

Q = 8
nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
lat = []
for ln in open('cycles_1_30.log'):
    if ln.startswith('lattice'):
        v = dict(kv.split('=') for kv in ln.split()[1:5])
        if nmin <= int(v['N']) <= nmax:
            lat.append((int(v['a']), int(v['b']), int(v['s'])))


def saturates(g0, g1, p):
    N = g0.shape[0]
    S = (g0 == 1) & (g1 == 1); D = (g0 == 0) & (g1 == 0)
    n = N * N; src, snk = n, n + 1
    idx = np.arange(n).reshape(N, N)
    rows, cols, caps = [], [], []
    for sh in ((0, 1), (1, 0)):
        u = idx.ravel(); v = np.roll(idx, (-sh[0], -sh[1]), (0, 1)).ravel()
        rows += [u, v]; cols += [v, u]; caps += [np.full(n, p), np.full(n, p)]
    s_ = idx[S]; d_ = idx[D]
    rows += [np.full(len(s_), src), d_]; cols += [s_, np.full(len(d_), snk)]
    caps += [np.full(len(s_), Q), np.full(len(d_), Q)]
    G = csr_matrix((np.concatenate(caps).astype(np.int32), (np.concatenate(rows), np.concatenate(cols))), shape=(n + 2, n + 2))
    G.sum_duplicates()
    return maximum_flow(G, src, snk).flow_value == Q * int(S.sum())


def least_c(g0, g1):
    if not ((g0 == 1) & (g1 == 1)).any():
        return 0
    for p in range(1, 4 * Q + 1):
        if saturates(g0, g1, p):
            return p
    return None


hist, worst, n_orb = Counter(), [], 0
for a, b, s in lat:
    out = p2dump_cached(a, b, s, still=bool(os.environ.get('STILL')))
    for ln in out.splitlines():
        if not ln.startswith('P2'):
            continue
        _, a_, b_, s_, x, y = ln.split()
        g0 = torus_to_square(a, b, s, int(x)); g1 = torus_to_square(a, b, s, int(y))
        assert (step(g0) == g1).all() and (step(g1) == g0).all()
        p = least_c(g0, g1)
        n_orb += 1
        dens = Fraction(int(g0.sum() + g1.sum()), 2 * g0.size)
        hist[(p, dens == Fraction(1, 2))] += 1
        if p is None or p > Q // 2:
            worst.append((p, a, b, s, x, y, dens))
print(f"tori with {nmin}..{nmax} cells: {len(lat)} lattices, {n_orb} {'still lifes' if os.environ.get('STILL') else 'period-2 orbits'}")
for (p, half), c in sorted(hist.items(), key=lambda t: (t[0][0] if t[0][0] is not None else 99, t[0][1])):
    print(f"  least c = {p}/{Q}: {c} orbits{' (density 1/2)' if half else ''}")
print(f"  orbits needing c > 1/2: {len(worst)}")
for w in worst[:10]:
    print("  c =", w[0], "/", Q, "torus", w[1:4], "x", w[4], "y", w[5], "density", w[6])
