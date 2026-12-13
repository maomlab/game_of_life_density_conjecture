"""B.13 (2026-12-13): does the strip LP of a class set split into independent blocks?  The LP's variables are h on
product vertices (one per strongly connected component of cycle edges, after the cycle restriction) and phi on
(skeleton state, row-pair letter) entries, shared by every strip that reads them, as top or as bottom copy.  Two
components are coupled iff they read a common phi entry.  Prints the blocks (union-find of components over shared
phi entries): their number, sizes in cycle edges, and the classes of the largest ones (sector / outside counts).

usage: python3 search/strip_phi_blocks.py DEPTH   (BASE_CLASSES as in strip_coupled_eta.py; SECTOR=json of the
sector classes, default the 69)"""
import json
import os
import sys
import time
from collections import Counter, defaultdict

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from gol_density import pairwin, strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
t0 = time.time()
depth = int(sys.argv[1])
classes = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
sector = set(int(r) for r in json.load(open(os.environ.get('SECTOR', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json')))))
canon = pairwin.canon_table()
W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
S.skeleton_table(sk)
PA = S.build_product_arrays(W, sk)
st = np.flatnonzero(PA.kind == 0)
n = PA.nverts
_, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (PA.src[st], PA.dst[st])), shape=(n, n)), directed=True, connection='strong')
sz = np.bincount(lab)
on = (lab[PA.src[st]] == lab[PA.dst[st]]) & ((sz[lab[PA.src[st]]] > 1) | (PA.src[st] == PA.dst[st]))
e = st[on]
comp = lab[PA.src[e]]
TOP, BOT = S._topbot()
L = 64
ktop = PA.k[e].astype(np.int64) * L + TOP[PA.c[e]]
kbot = PA.kk[e].astype(np.int64) * L + BOT[PA.c[e]]
print(f'{len(classes)} classes, depth {depth}: K {sk.K}, {len(e)} cycle edges in {len(np.unique(comp))} components ({time.time() - t0:.0f}s)', flush=True)
# union-find over components through shared phi entries
uc, cinv = np.unique(comp, return_inverse=True)
nc = len(uc)
keys = np.concatenate([ktop, kbot])
cc = np.concatenate([cinv, cinv])
uk, kinv = np.unique(keys, return_inverse=True)
# bipartite graph components x phi entries
G = sp.csr_matrix((np.ones(len(cc)), (cc, nc + kinv)), shape=(nc + len(uk), nc + len(uk)))
nb, blab = connected_components(G, directed=False)
bcomp = blab[:nc]
bsize = Counter()
for b, cnt in zip(bcomp[cinv], np.ones(len(e), dtype=np.int64)):
    pass
bsize = np.bincount(bcomp[cinv], minlength=nb)
order = np.argsort(-bsize)
nonempty = int((bsize > 0).sum())
print(f'independent LP blocks (components coupled through shared phi entries): {nonempty}; '
      f'largest {[int(bsize[b]) for b in order[:10]]} cycle edges', flush=True)
lut = {}
for w in map(int, W):
    l, m, r = S.window_letters(w)
    lut[(l << 12) | (m << 6) | r] = int(canon[w])
hx = PA.chi[e] != 127
key = (PA.va[PA.src[e]].astype(np.int64) << 12) | (PA.vb[PA.src[e]].astype(np.int64) << 6) | PA.c[e].astype(np.int64)
bl = bcomp[cinv]
for b in order[:6]:
    if bsize[b] == 0:
        break
    sel = (bl == b) & hx
    cls = {lut[int(x)] for x in np.unique(key[sel])}
    print(f'  block of {int(bsize[b])} cycle edges, {int((bcomp == b).sum())} components: {len(cls & sector)} sector classes, '
          f'{len(cls - sector)} others', flush=True)
