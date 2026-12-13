"""B.2 (2026-12-13): the strongly connected components of the depth-d product graph of a class set, with
the classes each one reads (sector / phase / other).  Separate components are independent LPs: if the
outside phases sit in components of their own, they never share a periodic row with the sector.

usage: python3 search/strip_scc_classes.py DEPTH CLASSES.json [SECTOR.json] [PHASES.json]"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from gol_density import pairwin, strips as S  # noqa: E402

t0 = time.time()
depth = int(sys.argv[1])
cls = [int(c) for c in json.load(open(sys.argv[2]))]
sector = set(int(c) for c in json.load(open(sys.argv[3]))) if len(sys.argv) > 3 else set()
phases = set(int(c) for c in json.load(open(sys.argv[4]))) if len(sys.argv) > 4 else set()
W = np.intersect1d(pairwin.class_members(cls), np.flatnonzero(pairwin.admissible_table()))
sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
S.skeleton_table(sk)
PA = S.build_product_arrays(W, sk)
st = np.flatnonzero((PA.kind == 0) & (PA.chi != 127))
n = PA.nverts
_, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (PA.src[st], PA.dst[st])), shape=(n, n)),
                              directed=True, connection='strong')
same = lab[PA.src[st]] == lab[PA.dst[st]]
st, comp = st[same], lab[PA.src[st[same]]]
canon = pairwin.canon_table()
code = (PA.va[PA.src[st]].astype(np.int64) << 12) | (PA.vb[PA.src[st]].astype(np.int64) << 6) | PA.c[st].astype(np.int64)
# window code from the three column letters
lut = {}
for w in map(int, W):
    l, m, r = S.window_letters(w)
    lut[(l << 12) | (m << 6) | r] = int(canon[w])
cl = np.array([lut[int(k)] for k in code])
chi = PA.chi[st].astype(float)
print(f'{len(cls)} classes, depth {depth}: K {sk.K}, {len(st)} cycle edges in {len(np.unique(comp))} components ({time.time() - t0:.0f}s)')
rows = []
for c in np.unique(comp):
    msk = comp == c
    cs = set(np.unique(cl[msk]).tolist())
    rows.append((int(msk.sum()), len(cs), len(cs & sector), len(cs & phases), len(cs - sector - phases), float(chi[msk].max()), float(chi[msk].mean())))
rows.sort(reverse=True)
print('edges classes sector phase other max_chi mean_chi')
for r in rows[:25]:
    print(*r)
mixed = [r for r in rows if r[2] and (r[3] or r[4])]
print(f'components reading sector and outside classes: {len(mixed)}; sector and phase classes: {sum(1 for r in rows if r[2] and r[3])}; '
      f'phase-only: {sum(1 for r in rows if r[3] and not r[2])}')
