"""Check search/strip_lean_fold.py against the full build of search/strip_group_cert.py + strip_sym.reduce_lp
(2026-12-13): the folded matrix (up to explicit zeros), the folded rhs, P @ y, the used columns and the slacks
of all rows.  usage: [WORDS=...] [DEPTH=4] [BASE_CLASSES=...] python3 search/strip_lean_fold_test.py"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'src'))
sys.path.insert(0, HERE)
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_lean_fold as LF  # noqa: E402
import strip_sym  # noqa: E402

t0 = time.time()
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(HERE, '..', 'hpc/units/data/S69_classes.json'))))]
depth = int(os.environ.get('DEPTH', '4'))
W = np.intersect1d(pairwin.class_members(base), np.flatnonzero(pairwin.admissible_table()))
sk = S.with_words_env(S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down')))
T = S.skeleton_table(sk)
PA = S.build_product_arrays(W, sk)
TOP, BOT = S._topbot()
assert all(TOP[d] == LF.strip_sym_top(d) and BOT[d] == LF.strip_sym_bot(d) for d in range(64))
m, n = PA.nedges, PA.nverts
step = PA.kind == 0
term = ~step
gt, gb = TOP[PA.c], BOT[PA.c]
keys_phi = np.unique(np.concatenate([PA.k[step].astype(np.int64) * 16 + gt[step], PA.kk[step].astype(np.int64) * 16 + gb[step]]))
keys_psi = np.unique(np.concatenate([PA.k[term], PA.kk[term]]).astype(np.int64))
o_h, o_phi = 2, 2 + n
o_psi = o_phi + len(keys_phi)
nvar = o_psi + len(keys_psi)
colp = lambda a, g: o_phi + np.searchsorted(keys_phi, a.astype(np.int64) * 16 + g)   # noqa: E731
colq = lambda a: o_psi + np.searchsorted(keys_psi, a.astype(np.int64))              # noqa: E731
hasx = step & (PA.chi != 127)
e = np.arange(m)
rows, cols, vals = [e, e], [o_h + PA.dst, o_h + PA.src], [np.ones(m), -np.ones(m)]
es = e[step]
rows += [es, es]
cols += [colp(PA.kk[step], gb[step]), colp(PA.k[step], gt[step])]
vals += [-np.ones(len(es)), np.ones(len(es))]
et = e[term]
rows += [et, et]
cols += [colq(PA.kk[term]), colq(PA.k[term])]
vals += [-np.ones(len(et)), np.ones(len(et))]
rows.append(np.array([m, m])); cols.append(np.array([o_h + 1, 1])); vals.append(np.array([-1.0, -1.0]))
A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m + 1, nvar))
rhs = np.concatenate([np.where(hasx, -PA.chi.astype(np.float64), 0.0), [0.0]])
G_ = sp.csr_matrix((np.ones(m), (PA.src, PA.dst)), shape=(n, n))
_, lab_ = connected_components(G_, directed=True, connection='strong')
sz_ = np.bincount(lab_)
keep = np.r_[(lab_[PA.src] == lab_[PA.dst]) & ((sz_[lab_[PA.src]] > 1) | (PA.src == PA.dst)), True]
print(f'K {sk.K}, {n} vertices, {m} edges, {int(keep.sum()) - 1} kept ({time.time() - t0:.0f}s)', flush=True)
t1 = time.time()
P_, rep_, info_ = strip_sym.reduce_lp(PA, T, keys_phi, keys_psi, o_h, o_phi, o_psi, nvar, np.flatnonzero(keep))
A_r = (A[rep_] @ P_).tocsr()
print(f'reduce_lp: {A_r.shape}, {A_r.nnz} nonzeros ({time.time() - t1:.1f}s)', flush=True)
t1 = time.time()
A_l, b_l, maps = LF.fold(PA, T, keys_phi, keys_psi, o_h, o_phi, o_psi, nvar, keep[:m], lambda e_: rhs[e_])
print(f'lean fold: {A_l.shape}, {A_l.nnz} nonzeros, index {A_l.indices.dtype}, data {A_l.dtype} ({time.time() - t1:.1f}s)', flush=True)
ok = True
if A_r.shape != A_l.shape:
    print('SHAPE MISMATCH', A_r.shape, A_l.shape); ok = False
else:
    D_ = (A_r - A_l.astype(np.float64)).tocsr()
    D_.eliminate_zeros()
    print(f'difference: {D_.nnz} nonzeros; rhs max diff {np.abs(b_l - rhs[rep_]).max():.1e}', flush=True)
    ok &= D_.nnz == 0 and np.abs(b_l - rhs[rep_]).max() == 0
rng = np.random.default_rng(1)
y = rng.standard_normal(A_r.shape[1])
dx = np.abs(LF.expand(maps, y) - P_ @ y).max()
used_a = np.zeros(nvar, dtype=bool)
used_a[A[np.flatnonzero(keep)].indices] = True
used_l = LF.used_columns(PA, keys_phi, keys_psi, o_h, o_phi, o_psi, nvar, keep[:m])
x = rng.standard_normal(nvar)
ds = np.abs(LF.edge_slacks(PA, x, keys_phi, keys_psi, o_h, o_phi, o_psi, lambda e_: rhs[e_]) - (rhs[:m] - (A @ x)[:m])).max()
print(f'P y max diff {dx:.1e}; used columns equal {bool((used_a == used_l).all())}; slack max diff {ds:.1e}', flush=True)
ok &= dx < 1e-12 and bool((used_a == used_l).all()) and ds < 1e-9
print('LEAN_FOLD MATCHES' if ok else 'LEAN_FOLD DIFFERS', flush=True)
sys.exit(0 if ok else 1)
