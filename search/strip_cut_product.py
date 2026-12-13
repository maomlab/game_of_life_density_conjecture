"""B.13 (2026-12-13): the exact cut-and-restart product.  The skeleton of the core W runs with restart-on-death
(one canonical run per row pair); the product is built over ALL admissible windows, so every vertex a
configuration can reach after cuts (windows outside W, boundedly many per row) and restarts is present.
Only genuine edges (window in W, no restart) may lie on cycles.  Reports the cycle size, the classes on
cycles and the strip LP's eta, against the plain product.

usage: python3 search/strip_cut_product.py DEPTH [EXTRA_HEX ...]   (BASE_CLASSES as in strip_coupled_eta.py;
LP=1 solves, COUPLE for coupling)"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gol_density import pairwin, strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
t0 = time.time()
depth = int(sys.argv[1])
extra = [int(x, 16) for x in sys.argv[2:]]
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
classes = base + [c for c in extra if c not in base]
adm = np.flatnonzero(pairwin.admissible_table())
W = np.intersect1d(pairwin.class_members(classes), adm)
sk0 = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
R = CE.restart_skeleton(sk0)
S.skeleton_table(R)
PA = S.build_product_arrays(adm, R)                      # every admissible window: cuts included
tab = R.orig_tab
ko = np.array([int(x) if x != S.DEAD else -1 for x in R.states], dtype=np.int64)
TOP, BOT = S._topbot()
st = np.flatnonzero(PA.kind == 0)
restart = (tab[ko[PA.k[st]], TOP[PA.c[st]]] < 0) | (tab[ko[PA.kk[st]], BOT[PA.c[st]]] < 0)
WL = np.zeros(1 << 18, dtype=bool)
for w in map(int, W):
    l, m, r = S.window_letters(w)
    WL[(l << 12) | (m << 6) | r] = True
key = (PA.va[PA.src[st]].astype(np.int64) << 12) | (PA.vb[PA.src[st]].astype(np.int64) << 6) | PA.c[st].astype(np.int64)
hx = PA.chi[st] != 127
genuine = ~restart & (~hx | WL[key])
print(f'{len(classes)} classes, depth {depth}: K {sk0.K}; cut-and-restart product over {len(adm)} admissible windows: '
      f'{PA.nverts} vertices, {len(st)} step edges ({int(restart.sum())} restart, {int((hx & ~WL[key] & ~restart).sum())} cut), '
      f'{int(genuine.sum())} genuine ({time.time() - t0:.0f}s)', flush=True)
g = st[genuine]
n = PA.nverts
_, lab = connected_components(sp.csr_matrix((np.ones(len(g)), (PA.src[g], PA.dst[g])), shape=(n, n)), directed=True, connection='strong')
sz = np.bincount(lab)
on = (lab[PA.src[g]] == lab[PA.dst[g]]) & ((sz[lab[PA.src[g]]] > 1) | (PA.src[g] == PA.dst[g]))
print(f'cycle edges (genuine): {int(on.sum())}', flush=True)
canon = pairwin.canon_table()
lut = {}
for w in map(int, W):
    l, m, r = S.window_letters(w)
    lut[(l << 12) | (m << 6) | r] = int(canon[w])
kg = key[genuine][on]
cyc_cls = {lut[int(x)] for x in np.unique(kg[PA.chi[g][on] != 127])}
print(f'classes on cycles: {len(cyc_cls)} of {len(set(int(canon[w]) for w in W))}', flush=True)
if os.environ.get('LP'):
    keep = np.zeros(PA.nedges, dtype=bool)
    keep[g[on]] = True
    for f in ('src', 'dst', 'kind', 'k', 'kk', 'c', 'chi'):
        setattr(PA, f, getattr(PA, f)[keep])
    CE.S.build_product_arrays = lambda W_, sk_: PA
    names = [x for x in os.environ.get('COUPLE', '').split(',') if x]
    L = CE.build(depth, extra, names, t0=time.time())
    res = CE.S._linprog(np.r_[1.0, np.zeros(L['nvar'] - 1)], L['A'], L['rhs'], L['lo'], L['hi'], os.environ.get('METHOD', 'highspy-ipm'))
    print(f'cut-and-restart product: eta = {res.x[0] if res.x is not None else None!r} ({res.message}; {time.time() - t0:.0f}s)', flush=True)
