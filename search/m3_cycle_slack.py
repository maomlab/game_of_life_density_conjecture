"""M.3 at depth d: can every product cycle of the non-genuine period-10 bands be slack at eta = 0?  (2026-12-06)

search/m3_slack_lp.py asked this at depth 4 on the near-tight set of our exact certificate.  Here the
cycles are enumerated directly in the product graph of the depth-d extension skeleton (the graph is
deterministic in the column letter: from every vertex, read the band's 10 letters, keep the walks that
return), so the test runs at any depth.  LP: the strip LP of `strips.solve_arrays` with eta fixed to 0,
plus one row per band cycle, sum over its edges of w_e(phi) + s_c <= 0 (the vertex potentials telescope
on a cycle), 0 <= s_c <= 1, maximize sum s_c.  A band is not in the tight set T iff all of its cycles
have s_c > 0 for one optimal certificate; the LP reports, per band, the smallest s_c at its optimum.
DEPTH=4 builds the skeleton; DEPTH=5 reads results/local/S69_ext5_product_table.npy
(the minimal depth-5 up automaton results/local/S69_ext5_up.bin, 25 945 states, times its flip).
usage: DEPTH=5 python3 search/m3_cycle_slack.py OUT.json"""
import json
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
print(f'depth {depth}: K {sk.K}, {PA.nverts} vertices, {PA.nedges} edges ({time.time() - t0:.0f}s)', flush=True)

bands = []
for line in open(os.path.join(ROOT, 'search/logs/m3_genuine_p10.txt')):
    f = line.split()
    if f[3] == 'not':
        bands.append((int(f[0]), int(f[1])))
dl = {(S.top(d), S.bot(d)): d for d in range(64)}
step = PA.kind == 0
eidx = np.flatnonzero(step)
key = PA.src[step].astype(np.int64) * 64 + PA.c[step]
order = np.argsort(key)
ks, es = key[order], eidx[order]
starts = np.unique(PA.src[step])
cycles, cband = [], []
for bi, (u, v) in enumerate(bands):
    L = [dl[((u >> (4 * j)) & 15, (v >> (4 * j)) & 15)] for j in range(10)]
    cur = starts.astype(np.int64)
    path = []
    for d in L:
        q = cur * 64 + d
        i = np.minimum(np.searchsorted(ks, q), len(ks) - 1)
        ok = (ks[i] == q) & (cur >= 0)
        e = np.where(ok, es[i], -1)
        path.append(e)
        cur = np.where(ok, PA.dst[np.maximum(e, 0)], -1)
    back = (cur == starts) & (cur >= 0)
    for j in np.flatnonzero(back):
        cycles.append([int(p[j]) for p in path])
        cband.append(bi)
nc = len(cycles)
print(f'{len(bands)} bands, {nc} product cycles ({time.time() - t0:.0f}s)', flush=True)

TOP, BOT = S._topbot()
m, n = PA.nedges, PA.nverts
term = ~step
gt, gb = TOP[PA.c], BOT[PA.c]
keys_phi = np.unique(np.concatenate([PA.k[step].astype(np.int64) * 16 + gt[step], PA.kk[step].astype(np.int64) * 16 + gb[step]]))
keys_psi = np.unique(np.concatenate([PA.k[term], PA.kk[term]]).astype(np.int64))
o_h, o_phi = 2, 2 + n
o_psi = o_phi + len(keys_phi)
o_s = o_psi + len(keys_psi)
nvar = o_s + nc
colp = lambda a, g: o_phi + np.searchsorted(keys_phi, np.asarray(a).astype(np.int64) * 16 + g)   # noqa: E731
colq = lambda a: o_psi + np.searchsorted(keys_psi, np.asarray(a).astype(np.int64))              # noqa: E731
ee = np.arange(m)
hasx = step & (PA.chi != 127)
# edge rows as in solve_arrays: h(dst) - h(src) - phi(kk, bot) + phi(k, top) [- eta if x] <= -chi
rows, cols, vals = [ee, ee], [o_h + PA.dst, o_h + PA.src], [np.ones(m), -np.ones(m)]
es_ = ee[step]
rows += [es_, es_]
cols += [colp(PA.kk[step], gb[step]), colp(PA.k[step], gt[step])]
vals += [-np.ones(len(es_)), np.ones(len(es_))]
rows.append(ee[hasx]); cols.append(np.zeros(int(hasx.sum()), dtype=np.int64)); vals.append(-np.ones(int(hasx.sum())))
et = ee[term]
rows += [et, et]
cols += [colq(PA.kk[term]), colq(PA.k[term])]
vals += [-np.ones(len(et)), np.ones(len(et))]
rows.append(np.array([m, m])); cols.append(np.array([o_h + 1, 1])); vals.append(np.array([-1.0, -1.0]))
rhs = [np.where(hasx, -PA.chi.astype(np.float64), 0.0), [0.0]]
# cycle rows: sum_e [-phi(kk, bot) + phi(k, top)] + s_c <= -sum_e chi_e   (eta = 0, h telescopes)
cr, cc, cv, cb = [], [], [], []
for ci, cyc in enumerate(cycles):
    cyc = np.array(cyc)
    r = m + 1 + ci
    cr += [np.full(len(cyc), r), np.full(len(cyc), r), [r]]
    cc += [colp(PA.kk[cyc], gb[cyc]), colp(PA.k[cyc], gt[cyc]), [o_s + ci]]
    cv += [-np.ones(len(cyc)), np.ones(len(cyc)), [1.0]]
    chi = PA.chi[cyc]
    cb.append(-float(np.where(chi != 127, chi, 0).sum()))
rows += [np.concatenate(cr).astype(np.int64)]; cols += [np.concatenate(cc).astype(np.int64)]; vals += [np.concatenate(cv)]
rhs.append(cb)
A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m + 1 + nc, nvar))
b = np.concatenate([np.asarray(x, dtype=np.float64) for x in rhs])
cvec = np.zeros(nvar); cvec[o_s:] = -1.0
lo, hi = np.full(nvar, -1e3), np.full(nvar, 1e3)
lo[o_h] = hi[o_h] = 0.0
lo[0] = hi[0] = 0.0
lo[1], hi[1] = 0.0, np.inf
lo[o_s:], hi[o_s:] = 0.0, 1.0
res = S._linprog(cvec, A, b, lo, hi, 'highspy-ipm')
s = np.asarray(res.x[o_s:]) if res.x is not None else np.full(nc, np.nan)
cband = np.array(cband)
per = {f'{bands[bi][0]:x}:{bands[bi][1]:x}': float(s[cband == bi].min()) for bi in range(len(bands)) if (cband == bi).any()}
out = dict(depth=depth, K=int(sk.K), verts=int(n), edges=int(m), bands=len(bands), cycles=nc, status=str(res.message),
           total_slack=float(np.nansum(s)), cycles_slack=int((s > 1e-6).sum()),
           bands_all_slack=int(sum(v > 1e-6 for v in per.values())), per_band_min_slack=per,
           seconds=round(time.time() - t0))
json.dump(out, open(sys.argv[1], 'w'), indent=1)
print({k: v for k, v in out.items() if k != 'per_band_min_slack'}, flush=True)
