"""B.11 gauge (2026-12-13): the phase-split cycles of a strip skeleton.  A cut that moves restarts the
skeleton from its start state on a row whose bulk run is elsewhere; on most rows the two runs agree
within a few letters, but on some periodic rows they never do.  Pair product: (k1, k2) with k1 the bulk
state (top copy, transitions restricted to the (state, letter) pairs read by cycle edges of the product
graph) and k2 the restarted run (any live transition), started at (k, start) for every cycle state k.
Its strongly connected components off the diagonal are the phase-split cycles; a gauge-consistent
certificate needs equal phi-sums along both coordinates of each of them.

usage: python3 search/strip_gauge_pairs.py DEPTH [EXTRA_HEX ...]   (base: BASE_CLASSES, default the 69)"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'src'))
from gol_density import pairwin, strips as S  # noqa: E402

t0 = time.time()
depth = int(sys.argv[1])
extra = [int(x, 16) for x in sys.argv[2:]]
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
classes = base + [c for c in extra if c not in base]
W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
tab = S.skeleton_table(sk)
K = tab.shape[0]
PA = S.build_product_arrays(W, sk)
n, m = PA.nverts, PA.nedges
G = sp.csr_matrix((np.ones(m), (PA.src, PA.dst)), shape=(n, n))
_, lab = connected_components(G, directed=True, connection='strong')
sz = np.bincount(lab)
keep = (lab[PA.src] == lab[PA.dst]) & (sz[lab[PA.src]] > 1) & (PA.kind == 0)
TOP, _ = S._topbot()
E = np.flatnonzero(keep)
allowed = np.zeros((K, 16), dtype=bool)
allowed[PA.k[E], TOP[PA.c[E]]] = True
cyc = np.flatnonzero(allowed.any(1))
print(f'{len(classes)} classes, depth {depth}: K {K}, {len(cyc)} bulk states, {int(allowed.sum())} bulk (state, letter) pairs '
      f'({time.time() - t0:.0f}s)', flush=True)
# BFS over pairs, encoded k1 * K + k2
seen = {}
src_l, dst_l = [], []
front = np.unique(cyc.astype(np.int64) * K + 0)
idx = {int(p): i for i, p in enumerate(front)}
order = list(front)
fi = 0
while fi < len(order):
    blk = np.array(order[fi:fi + 200000], dtype=np.int64)
    base_i = fi
    fi += len(blk)
    k1, k2 = blk // K, blk % K
    for g in range(16):
        ok = allowed[k1, g] & (tab[k2, g] >= 0)
        if not ok.any():
            continue
        n1, n2 = tab[k1[ok], g].astype(np.int64), tab[k2[ok], g].astype(np.int64)
        nxt = n1 * K + n2
        srcs = base_i + np.flatnonzero(ok)
        for s_, p in zip(srcs.tolist(), nxt.tolist()):
            j = idx.get(p)
            if j is None:
                j = len(order)
                idx[p] = j
                order.append(p)
            src_l.append(s_)
            dst_l.append(j)
    if len(order) > 3e7:
        print('too many pairs; stopping', flush=True)
        break
N = len(order)
order = np.array(order, dtype=np.int64)
src_a, dst_a = np.array(src_l), np.array(dst_l)
print(f'pair product: {N} pairs, {len(src_a)} edges ({time.time() - t0:.0f}s)', flush=True)
PG = sp.csr_matrix((np.ones(len(src_a)), (src_a, dst_a)), shape=(N, N))
_, plab = connected_components(PG, directed=True, connection='strong')
psz = np.bincount(plab)
diag = (order // K) == (order % K)
oncyc = (psz[plab] > 1) | np.isin(np.arange(N), src_a[src_a == dst_a])
off = oncyc & ~diag
comps = np.unique(plab[off])
print(f'pairs on cycles: {int(oncyc.sum())}; off the diagonal: {int(off.sum())} in {len(comps)} components '
      f'(sizes {sorted(psz[comps].tolist(), reverse=True)[:20]})', flush=True)
# letters read inside the off-diagonal components
inside = off[src_a] & off[dst_a] & (plab[src_a] == plab[dst_a])
k1s = order[src_a[inside]] // K
print(f'bulk (state, letter) pairs on phase-split cycles: {len(np.unique(k1s))} bulk states of {len(cyc)}', flush=True)
