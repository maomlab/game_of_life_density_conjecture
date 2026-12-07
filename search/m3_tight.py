"""M.3: the tight set T of the eta = 0 strip LP at depth DEPTH, from an interior point  (2026-12-07).

T = edges tight in every eta = 0 certificate (on the extension skeleton of the 69 classes).  With a zero
objective the optimal face is the whole feasible set, and HiGHS's interior point method without
crossover ends near its analytic center: an edge that is slack in some feasible certificate is slack
there.  So the edge slacks of that point split into ~0 (T) and clearly positive.  Writes OUT.npz (slack
per edge, with src, dst, kind, c, chi) and prints the slack histogram.  DEPTH=4 is the validation (the
40 non-genuine period-10 bands are in T there); DEPTH=5 reads results/local/S69_ext5_product_table.npy.
usage: DEPTH=5 python3 search/m3_tight.py OUT.npz"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
depth = int(os.environ.get('DEPTH', '4'))
t0 = time.time()
W = S.window_set('classes:' + os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))
if depth == 5:
    T = np.load(os.path.join(ROOT, 'results/local/S69_ext5_product_table.npy'))

    def fn(s, g):
        if s == S.DEAD:
            return S.DEAD
        t = int(T[s, g])
        return S.DEAD if t < 0 else t
    sk = S.Skeleton(fn, 0, 'ext5')
else:
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
PA = S.build_product_arrays(W, sk)
m, n = PA.nedges, PA.nverts
print(f'depth {depth}: K {sk.K}, {n} vertices, {m} edges ({time.time() - t0:.0f}s)', flush=True)

TOP, BOT = S._topbot()
step = PA.kind == 0
term = ~step
gt, gb = TOP[PA.c], BOT[PA.c]
keys_phi = np.unique(np.concatenate([PA.k[step].astype(np.int64) * 16 + gt[step], PA.kk[step].astype(np.int64) * 16 + gb[step]]))
keys_psi = np.unique(np.concatenate([PA.k[term], PA.kk[term]]).astype(np.int64))
o_h, o_phi = 2, 2 + n
o_psi = o_phi + len(keys_phi)
nvar = o_psi + len(keys_psi)
colp = lambda a, g: o_phi + np.searchsorted(keys_phi, np.asarray(a).astype(np.int64) * 16 + g)   # noqa: E731
colq = lambda a: o_psi + np.searchsorted(keys_psi, np.asarray(a).astype(np.int64))              # noqa: E731
ee = np.arange(m)
hasx = step & (PA.chi != 127)
rows, cols, vals = [ee, ee], [o_h + PA.dst, o_h + PA.src], [np.ones(m), -np.ones(m)]
es_ = ee[step]
rows += [es_, es_]
cols += [colp(PA.kk[step], gb[step]), colp(PA.k[step], gt[step])]
vals += [-np.ones(len(es_)), np.ones(len(es_))]
et = ee[term]
rows += [et, et]
cols += [colq(PA.kk[term]), colq(PA.k[term])]
vals += [-np.ones(len(et)), np.ones(len(et))]
rows.append(np.array([m, m])); cols.append(np.array([o_h + 1, 1])); vals.append(np.array([-1.0, -1.0]))
A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m + 1, nvar))
b = np.concatenate([np.where(hasx, -PA.chi.astype(np.float64), 0.0), [0.0]])
cvec = np.zeros(nvar)
lo, hi = np.full(nvar, -1e3), np.full(nvar, 1e3)
lo[o_h] = hi[o_h] = 0.0
lo[0] = hi[0] = 0.0
lo[1], hi[1] = 0.0, 1e3
res = S._linprog(cvec, A, b, lo, hi, 'highspy-ipm')
print(f'LP: {res.message} ({time.time() - t0:.0f}s)', flush=True)
x = np.asarray(res.x)
slack = b[:m] - A[:m] @ x
np.savez_compressed(sys.argv[1], slack=slack, src=PA.src, dst=PA.dst, kind=PA.kind, c=PA.c, chi=PA.chi,
                    k=PA.k, kk=PA.kk, nverts=n)
ss = slack[hasx]
print('slack on checked step edges: min %.3g; counts below 1e-9, 1e-7, 1e-5, 1e-3, 1e-1: %s; total %d'
      % (ss.min(), [int((ss < t).sum()) for t in (1e-9, 1e-7, 1e-5, 1e-3, 1e-1)], len(ss)), flush=True)
hist = np.histogram(np.log10(np.maximum(ss, 1e-16)), bins=np.arange(-16, 4))
print('log10 slack histogram:', dict(zip(hist[1][:-1].astype(int).tolist(), hist[0].tolist())), flush=True)
