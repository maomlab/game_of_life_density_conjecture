"""Exact eta = 0 certificate by rounding at the analytic center of the optimal face  (2026-12-08).

When the duals of an LP optimum give a poor tight set T^ (rounding stalls at exact slack 1e-6..1e-3,
as for unions B, C1, C1L, D2 in search/strip_group_cert.py), take instead the strip LP at eta = 0 with
zero objective, solved by HiGHS IPM without crossover (search/m3_tight.py): it ends near the analytic
center of the feasible set, where exactly the edges tight in every eta = 0 certificate have slack ~0
and all others have a clear margin.  T^ = step edges with slack < TOL (default 1e-9) is then the
tight set of the face, and the exact tight-subspace solve of search/strip_g3_exact.py (common
denominator 2^25) should land in the face with the margins intact.
RUN.npz is the output of strip_group_cert.py (it holds the product arrays of the skeleton); writes
RUN_center.npz and, on success, RUN_center_exact.npz.
usage: [TOL=1e-9] python3 search/strip_center_cert.py RUN.npz"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
import strip_g3_exact  # noqa: E402

t0 = time.time()
run = sys.argv[1]
tol = float(os.environ.get('TOL', '1e-9'))
z = np.load(run)
src, dst, kind, k, kkk, c, chi = (z[a] for a in ('src', 'dst', 'kind', 'k', 'kk', 'c', 'chi'))
n, K = int(z['nverts']), z['phi'].shape[0]
m = len(src)
TOP, BOT = S._topbot()
step = kind == 0
term = ~step
gt, gb = TOP[c], BOT[c]
keys_phi = np.unique(np.concatenate([k[step].astype(np.int64) * 16 + gt[step], kkk[step].astype(np.int64) * 16 + gb[step]]))
keys_psi = np.unique(np.concatenate([k[term], kkk[term]]).astype(np.int64))
o_h, o_phi = 2, 2 + n
o_psi = o_phi + len(keys_phi)
nvar = o_psi + len(keys_psi)
colp = lambda a, g: o_phi + np.searchsorted(keys_phi, np.asarray(a).astype(np.int64) * 16 + g)   # noqa: E731
colq = lambda a: o_psi + np.searchsorted(keys_psi, np.asarray(a).astype(np.int64))              # noqa: E731
ee = np.arange(m)
hasx = step & (chi != 127)
rows, cols, vals = [ee, ee], [o_h + dst, o_h + src], [np.ones(m), -np.ones(m)]
es_ = ee[step]
rows += [es_, es_]
cols += [colp(kkk[step], gb[step]), colp(k[step], gt[step])]
vals += [-np.ones(len(es_)), np.ones(len(es_))]
et = ee[term]
rows += [et, et]
cols += [colq(kkk[term]), colq(k[term])]
vals += [-np.ones(len(et)), np.ones(len(et))]
rows.append(np.array([m, m])); cols.append(np.array([o_h + 1, 1])); vals.append(np.array([-1.0, -1.0]))
A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m + 1, nvar))
b = np.concatenate([np.where(hasx, -chi.astype(np.float64), 0.0), [0.0]])
lo, hi = np.full(nvar, -1e3), np.full(nvar, 1e3)
lo[o_h] = hi[o_h] = 0.0
lo[0] = hi[0] = 0.0
lo[1], hi[1] = 0.0, 1e3
print(f'{os.path.basename(run)}: K {K}, {n} vertices, {m} edges; zero-objective LP at eta = 0', flush=True)
res = S._linprog(np.zeros(nvar), A, b, lo, hi, 'highspy-ipm')
print(f'LP: {res.message} ({time.time() - t0:.0f}s)', flush=True)
if res.status != 0:
    sys.exit(1)
x = np.asarray(res.x)
slack = b[:m] - A[:m] @ x
ss = slack[hasx]
print('slack on checked step edges: min %.3g; counts below 1e-12, 1e-9, 1e-7, 1e-5, 1e-3: %s; total %d'
      % (ss.min(), [int((ss < t).sum()) for t in (1e-12, 1e-9, 1e-7, 1e-5, 1e-3)], len(ss)), flush=True)
phi = np.zeros((K, 16))
phi[keys_phi // 16, keys_phi % 16] = x[o_phi:o_psi]
psi = np.zeros(K)
psi[keys_psi] = x[o_psi:]
dual = np.where(hasx & (slack < tol), 1.0, 0.0)          # T^ = the tight set of the face
out = run.replace('.npz', '_center.npz')
np.savez_compressed(out, phi=phi, psi=psi, h=x[o_h:o_h + n], dual=dual, eta=0.0, C=x[1], src=src, dst=dst,
                    kind=kind, k=k, kk=kkk, c=c, chi=chi, nverts=n, slack=slack)
strip_g3_exact.main(out, 'exact', 0.5, 25)
