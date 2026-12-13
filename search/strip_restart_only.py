"""B.13 (2026-12-13): the restart-only part of the restart-on-death product.  Builds the plain product and the
restart product (search/strip_coupled_eta.py RESTART) of a class set at one depth, marks the restart-product
vertices whose (letters, original state pair) is not a plain-product vertex, and reports the strongly connected
components of genuine (non-restart) step edges: how many contain restart-only vertices (plain vertices are closed
under genuine steps, so no component mixes the two), their sizes, the classes they read, and the top and bottom
skeleton states compared with the plain product (is the restart-only state pair made of states that occur in the
plain product's cycles, only paired differently?).

usage: python3 search/strip_restart_only.py DEPTH   (BASE_CLASSES as in strip_coupled_eta.py)"""
import json
import os
import sys
import time
from collections import Counter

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
classes = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
canon = pairwin.canon_table()
sk0 = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
S.skeleton_table(sk0)
PP = S.build_product_arrays(W, sk0)
K0 = S.skeleton_table(sk0).shape[0]
R = CE.restart_skeleton(sk0)
S.skeleton_table(R)
PR = S.build_product_arrays(W, R)
PR = CE.drop_restart_edges(PR, R)
ko = np.array([int(x) if x != S.DEAD else -1 for x in R.states], dtype=np.int64)


def vkey(PA, v, kmap=None):
    k, kk = PA.vk[v].astype(np.int64), PA.vkk[v].astype(np.int64)
    if kmap is not None:
        k, kk = kmap[k], kmap[kk]
    return ((PA.va[v].astype(np.int64) * 64 + PA.vb[v]) * K0 + k) * K0 + kk


def cyc(PA):
    st = np.flatnonzero(PA.kind == 0)
    n = PA.nverts
    _, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (PA.src[st], PA.dst[st])), shape=(n, n)), directed=True, connection='strong')
    sz = np.bincount(lab)
    on = (lab[PA.src[st]] == lab[PA.dst[st]]) & ((sz[lab[PA.src[st]]] > 1) | (PA.src[st] == PA.dst[st]))
    return st[on], lab


ep, labp = cyc(PP)
er, labr = cyc(PR)
pkeys = np.unique(vkey(PP, np.flatnonzero(PP.vtype == 4)))
src = PR.src[er]
ronly = ~np.isin(vkey(PR, src, ko), pkeys)
print(f'{len(classes)} classes, depth {depth}: K {sk0.K}; plain cycle edges {len(ep)}, restart cycle edges {len(er)}, '
      f'{int(ronly.sum())} at restart-only vertices ({time.time() - t0:.0f}s)', flush=True)
comps = Counter(labr[src[ronly]].tolist())
mixed = set(labr[src[ronly]].tolist()) & set(labr[src[~ronly]].tolist())
print(f'restart-only cycle components: {len(comps)}; components mixing plain and restart-only vertices: {len(mixed)}; '
      f'largest: {sorted(comps.values(), reverse=True)[:12]}', flush=True)
# states: do the restart-only pairs use states that occur on plain cycles?
pk_top = set(PP.vk[PP.src[ep]].tolist())
pk_bot = set(PP.vkk[PP.src[ep]].tolist())
ktop = ko[PR.vk[src[ronly]]]
kbot = ko[PR.vkk[src[ronly]]]
print(f'restart-only cycle edges whose top state is on a plain cycle (as a top state): {np.isin(ktop, list(pk_top)).mean():.4f}; '
      f'bottom: {np.isin(kbot, list(pk_bot)).mean():.4f}; both: {(np.isin(ktop, list(pk_top)) & np.isin(kbot, list(pk_bot))).mean():.4f}', flush=True)
# classes read on restart-only cycles vs plain cycles
TOP, BOT = S._topbot()
lut = {}
for w in map(int, W):
    l, m, r = S.window_letters(w)
    lut[(l << 12) | (m << 6) | r] = int(canon[w])


def classes_of(PA, e):
    hx = PA.chi[e] != 127
    key = (PA.va[PA.src[e]].astype(np.int64) << 12) | (PA.vb[PA.src[e]].astype(np.int64) << 6) | PA.c[e].astype(np.int64)
    return Counter(lut[int(x)] for x in key[hx]), PA.chi[e][hx]


cr, chir = classes_of(PR, er[ronly])
cp, chip = classes_of(PP, ep)
print(f'classes on restart-only cycles: {len(cr)} (on plain cycles: {len(cp)}); mean chi over restart-only cycle edges {chir.mean():+.4f}, plain {chip.mean():+.4f}', flush=True)
tot = sum(cr.values())
print('top classes on restart-only cycles (share; share on plain cycles):', ', '.join(
    f'{c:05x} {n / tot:.3f} ({cp.get(c, 0) / sum(cp.values()):.3f})' for c, n in cr.most_common(15)), flush=True)
