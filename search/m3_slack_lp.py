"""M.3: can the 'non-genuine' tight bands be slack on the optimal face? (compute roadmap conj:genuine)

The tight set T of prop:round is the set of edges tight on the whole optimal face.  The exact
certificate forced the near-tight set T^ (51 077 edges) to be tight; T may be smaller.  This LP fixes
eta = 0 and maximizes the total slack (each capped at 1) on the edges of the given bands; a positive
optimum shows those edges are not in T.  Bands: the period-10 bands of T^ that are not row triples of
density-1/2 configurations of horizontal period 10 or 20 (search/logs/m3_genuine_p10.txt).
usage: python3 search/m3_slack_lp.py G3.npz GENUINE_P10.txt"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

t0 = time.time()
z = np.load(sys.argv[1])
TOP, BOT = S._topbot()
src, dst, kind, k, kk, c, chi = (z[x] for x in ('src', 'dst', 'kind', 'k', 'kk', 'c', 'chi'))
n, K = int(z['nverts']), z['phi'].shape[0]
# edges of the non-genuine bands: interior edges whose (top, bottom) row-pair letters along a cycle
# match a band; identify by the column letters of the band (any rotation) on T^ cycles
bad = []
for line in open(sys.argv[2]):
    f = line.split()
    if f[3] == 'not':
        u, v = int(f[0]), int(f[1])
        bad.append((u, v))
P = 10
e = np.load(sys.argv[1].replace('.npz', '_exact.npz'))
T = np.zeros(len(src), bool); T[e['T']] = True
Tidx = np.flatnonzero(T)
adj = {}
for ei in Tidx:
    adj.setdefault(int(src[ei]), []).append((int(dst[ei]), int(ei)))
badset = set(bad)


def band_code(cyc):
    Ls = [int(c[ei]) for ei in cyc]
    for r in range(P):
        R = Ls[r:] + Ls[:r]
        u = sum(S.top(d) << (4 * j) for j, d in enumerate(R)); v = sum(S.bot(d) << (4 * j) for j, d in enumerate(R))
        if (u, v) in badset:
            return True
    return False


B = np.zeros(len(src), bool)
ncyc = 0
for v0 in set(int(x) for x in src[Tidx]):
    stack = [(v0, [])]
    while stack:
        u, path = stack.pop()
        for w, ei in adj.get(u, ()):
            if w == v0 and len(path) == P - 1:
                cyc = path + [ei]
                if band_code(cyc):
                    B[cyc] = True
                    ncyc += 1
            elif w != v0 and len(path) < P - 1:
                stack.append((w, path + [ei]))
print(f'{len(bad)} bands; {ncyc} oriented 10-cycles of T^ carry them, {int(B.sum())} distinct edges ({time.time() - t0:.0f}s)', flush=True)
gt, gb = TOP[c], BOT[c]
# LP: variables eta (fixed 0), C, h, phi, psi, t_e (e in B, 0 <= t_e <= 1); rows as solve_arrays plus +t_e on B rows
m = len(src)
step = kind == 0
term = ~step
keys_phi = np.unique(np.concatenate([k[step].astype(np.int64) * 16 + gt[step], kk[step].astype(np.int64) * 16 + gb[step]]))
keys_psi = np.unique(np.concatenate([k[term], kk[term]]).astype(np.int64))
o_h, o_phi = 2, 2 + n
o_psi = o_phi + len(keys_phi)
o_t = o_psi + len(keys_psi)
Bi = np.flatnonzero(B)
nvar = o_t + len(Bi)
colp = lambda a, g: o_phi + np.searchsorted(keys_phi, a.astype(np.int64) * 16 + g)   # noqa: E731
cols_ = lambda a: o_psi + np.searchsorted(keys_psi, a.astype(np.int64))              # noqa: E731
ee = np.arange(m)
rows, cols, vals = [ee, ee], [o_h + dst, o_h + src], [np.ones(m), -np.ones(m)]
es = ee[step]
rows += [es, es]; cols += [colp(kk[step], gb[step]), colp(k[step], gt[step])]; vals += [-np.ones(len(es)), np.ones(len(es))]
hasx = step & (chi != 127)
rows.append(ee[hasx]); cols.append(np.zeros(int(hasx.sum()), dtype=np.int64)); vals.append(-np.ones(int(hasx.sum())))
et = ee[term]
rows += [et, et]; cols += [cols_(kk[term]), cols_(k[term])]; vals += [-np.ones(len(et)), np.ones(len(et))]
rows.append(Bi); cols.append(o_t + np.arange(len(Bi))); vals.append(np.ones(len(Bi)))
rows.append(np.array([m, m])); cols.append(np.array([o_h + 1, 1])); vals.append(np.array([-1.0, -1.0]))
rhs = np.concatenate([np.where(hasx, -chi.astype(np.float64), 0.0), [0.0]])
A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m + 1, nvar))
cvec = np.zeros(nvar); cvec[o_t:] = -1.0
lo, hi = np.full(nvar, -1e3), np.full(nvar, 1e3)
lo[o_h] = hi[o_h] = 0.0
lo[0] = hi[0] = 0.0
lo[1], hi[1] = 0.0, np.inf
lo[o_t:], hi[o_t:] = 0.0, 1.0
res = S._linprog(cvec, A, rhs, lo, hi, 'highspy-ipm')
tt = res.x[o_t:]
print(f'LP {res.message}: total slack on the bands\' T^ edges {tt.sum():.4f} (max {tt.max():.4f}); edges with slack > 1e-6: '
      f'{int((tt > 1e-6).sum())} of {len(Bi)} ({time.time() - t0:.0f}s)', flush=True)
