"""Do HB flows need to pass through rotors? (ROADMAP track B/S, 2026-11-28)

For each period-2 orbit on the tori with NMIN..NMAX cells: the least capacity p/8 on the orthogonal
edges that touch a rotor such that a flow exists with capacity 1/2 on all other edges (each stator
sends one unit, each dead cell absorbs at most one).  p = 0: the stators can reach the dead cells
without using any edge at a rotor.  usage (from search/torus): python3 hb_rotor_capacity.py NMIN NMAX"""
import sys, os
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
sys.path.insert(0, "."); from bg_defects import torus_to_square, step
sys.path.insert(0, ".."); from hb_p2_data_rule import p2dump_cached   # noqa: E402

Q = 8
nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
lat = []
for ln in open('cycles_1_30.log'):
    if ln.startswith('lattice'):
        v = dict(kv.split('=') for kv in ln.split()[1:5])
        if nmin <= int(v['N']) <= nmax:
            lat.append((int(v['a']), int(v['b']), int(v['s'])))


def ok(g0, g1, p):
    N = g0.shape[0]
    S = (g0 == 1) & (g1 == 1); D = (g0 == 0) & (g1 == 0); R = ~(S | D)
    n = N * N; src, snk = n, n + 1
    idx = np.arange(n).reshape(N, N)
    rows, cols, caps = [], [], []
    for sh in ((0, 1), (1, 0)):
        u = idx.ravel(); v = np.roll(idx, (-sh[0], -sh[1]), (0, 1)).ravel()
        rot = R.ravel()[u] | R.ravel()[v]
        cap = np.where(rot, p, Q // 2)
        rows += [u, v]; cols += [v, u]; caps += [cap, cap]
    s_ = idx[S]; d_ = idx[D]
    rows += [np.full(len(s_), src), d_]; cols += [s_, np.full(len(d_), snk)]
    caps += [np.full(len(s_), Q), np.full(len(d_), Q)]
    G = csr_matrix((np.concatenate(caps).astype(np.int32), (np.concatenate(rows), np.concatenate(cols))), shape=(n + 2, n + 2))
    G.eliminate_zeros()
    return maximum_flow(G, src, snk).flow_value == Q * int(S.sum())


hist, n_orb, worst = Counter(), 0, []
for a, b, s in lat:
    for ln in p2dump_cached(a, b, s).splitlines():
        if not ln.startswith('P2'):
            continue
        _, _, _, _, x, y = ln.split()
        g0 = torus_to_square(a, b, s, int(x)); g1 = torus_to_square(a, b, s, int(y))
        if not ok(g0, g1, Q // 2):
            hist['HB fails'] += 1
            continue
        p = next(p for p in range(0, Q // 2 + 1) if ok(g0, g1, p))
        hist[p] += 1
        n_orb += 1
        if p > 0 and len(worst) < 5:
            worst.append((p, a, b, s, x, y))
print(f"tori with {nmin}..{nmax} cells: {n_orb} period-2 orbits; least capacity on rotor edges (in eighths): {sorted(hist.items(), key=lambda t: str(t[0]))}")
for w in worst:
    print("  needs", w[0], "/ 8 at rotors: torus", w[1:4], "x", w[4], "y", w[5])
