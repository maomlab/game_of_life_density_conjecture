"""Size of the hybrid product (2026-12-14): the total-restart skeleton of a sector (SKEL_CLASSES) read on a
larger window set (BASE_CLASSES), no LP.  Prints vertices, step edges, restart edges, edges on cycles and the
number of distinct (k, kk) run pairs at the vertices, for each depth given.  The question is whether reading
every window keeps the product near the sector's own size, or whether independent restarts of the top and
bottom runs make the run pairs a product K x K.

usage: SKEL_CLASSES=..json BASE_CLASSES=..json [CASCADE=1] python3 search/strip_hybrid_size.py DEPTH [DEPTH ...]"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
from strip_coupled_eta import total_restart_skeleton  # noqa: E402

adm = np.flatnonzero(pairwin.admissible_table())
skc = [int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
bc = json.load(open(os.environ['BASE_CLASSES']))
bc = bc['S'] if isinstance(bc, dict) else bc
basec = sorted(set(int(r) for r in bc) | set(skc))
Wsk = np.intersect1d(pairwin.class_members(skc), adm)
W = np.intersect1d(pairwin.class_members(basec), adm)
for d in map(int, sys.argv[1:]):
    t0 = time.time()
    if os.environ.get('CASCADE'):
        from strip_cascade_skel import cascade_skeleton
        sk = cascade_skeleton(Wsk, W, d)
        S.skeleton_table(sk)
        PA = S.build_product_arrays(W, sk)
        st = PA.kind == 0
        rs = np.zeros(PA.nedges, dtype=bool)
    else:
        sk = total_restart_skeleton(S.product_skeleton(S.extension_skeleton(Wsk, d, 'up'), S.extension_skeleton(Wsk, d, 'down')))
        tab0 = sk.orig_tab
        S.skeleton_table(sk)
        PA = S.build_product_arrays(W, sk)
        st = PA.kind == 0
        ko = np.array([int(x) for x in sk.states], dtype=np.int64)
        TOP, BOT = S._topbot()
        rs = st & ((tab0[ko[PA.k], TOP[PA.c]] < 0) | (tab0[ko[PA.kk], BOT[PA.c]] < 0))
    G = sp.csr_matrix((np.ones(PA.nedges, dtype=np.int8), (PA.src, PA.dst)), shape=(PA.nverts, PA.nverts))
    _, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab)
    on = (lab[PA.src] == lab[PA.dst]) & ((sz[lab[PA.src]] > 1) | (PA.src == PA.dst))
    pairs = len(np.unique(PA.vk.astype(np.int64) * sk.K + PA.vkk))
    print(f'skeleton {len(skc)} classes on {len(basec)} classes ({len(W)} windows), depth {d}: K {sk.K}, '
          f'{PA.nverts} vertices, {int(st.sum())} step edges ({int(rs.sum())} restart), {int(on.sum())} on cycles, '
          f'{pairs} run pairs (K^2 = {sk.K ** 2}) ({time.time() - t0:.0f}s)', flush=True)
