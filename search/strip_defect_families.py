"""F.0/F.2 (2026-12-12): minimal cooperating defect families next to a certified base.

Every class outside the 165 certified classes has frequency 0 next to them alone (strip_cycle_filter.py),
but 239 outside classes lie on cycles of the depth-2 product of the 165 + 468 candidates jointly
(strip_cycle_core.py).  This script splits that cooperation into small families: in the depth-D product
graph of BASE + CANDIDATES, restricted to its cycles, it takes for every outside class c the shortest
cycle through a step edge reading c (breadth-first search from the heads of up to NEDGES such edges) and
records the set of outside classes read along it.  Each family X is a set of outside classes that do lie
on a common cycle at depth D; strip_cycle_filter / strip_cycle_core on BASE + X at a larger depth then
says whether the cooperation survives.

usage: [NEDGES=16] python3 search/strip_defect_families.py DEPTH OUT.jsonl BASE.json CANDIDATES.json"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import breadth_first_order, connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def main(depth, out, base_path, cand_path):
    depth = int(depth)
    nedges = int(os.environ.get('NEDGES', '16'))
    base = sorted(int(c) for c in json.load(open(base_path)))
    cand = sorted(int(c) for c in json.load(open(cand_path)))
    allc = sorted(set(base) | set(cand))
    adm = np.flatnonzero(pairwin.admissible_table())
    canon = pairwin.canon_table()
    W = np.intersect1d(pairwin.class_members(allc), adm)
    trip_of = {}
    for code in map(int, W):
        l, m, r = S.window_letters(code)
        trip_of[(l << 12) | (m << 6) | r] = int(canon[code])
    t0 = time.time()
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    S.skeleton_table(sk)
    PA = S.build_product_arrays(W, sk)
    n = PA.nverts
    st = np.flatnonzero(PA.kind == 0)
    s0, d0 = PA.src[st], PA.dst[st]
    _, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (s0, d0)), shape=(n, n)),
                                  directed=True, connection='strong')
    sz = np.bincount(lab)
    on = (lab[s0] == lab[d0]) & ((sz[lab[s0]] > 1) | (s0 == d0))
    st = st[on]
    src, dst = PA.src[st], PA.dst[st]
    trip = ((PA.va[src].astype(np.int64) << 12) | (PA.vb[src].astype(np.int64) << 6) | PA.c[st].astype(np.int64))
    cls = np.array([trip_of.get(int(t), -1) if ch != 127 else -1 for t, ch in zip(trip, PA.chi[st])], dtype=np.int64)
    baseset = set(base)
    outside = np.array([c >= 0 and c not in baseset for c in cls])
    G = sp.csr_matrix((np.arange(1, len(st) + 1, dtype=np.float64), (src, dst)), shape=(n, n))
    print(json.dumps({'depth': depth, 'classes': len(allc), 'K': int(sk.K), 'nverts': int(n),
                      'cycle_edges': int(len(st)), 'outside_cycle_edges': int(outside.sum()),
                      'outside_classes_on_cycles': int(len(np.unique(cls[outside]))),
                      'seconds': round(time.time() - t0, 1)}), flush=True)
    rng = np.random.default_rng(0)
    done = set()
    if os.path.exists(out):
        done = {json.loads(line)['class'] for line in open(out)}
    for c in np.unique(cls[outside]):
        if f'0x{c:05x}' in done:
            continue
        t1 = time.time()
        ed = np.flatnonzero(cls == c)
        if len(ed) > nedges:
            ed = rng.choice(ed, nedges, replace=False)
        best = None
        for e in ed:
            # shortest path dst[e] -> src[e] by BFS; the cycle is e followed by the path
            order, pred = breadth_first_order(G, int(dst[e]), directed=True, return_predecessors=True)
            if pred[src[e]] < 0 and src[e] != dst[e]:
                continue
            path, v = [], int(src[e])
            while v != int(dst[e]):
                u = int(pred[v])
                path.append((u, v))
                v = u
            if best is None or len(path) + 1 < len(best):
                best = [int(e)] + path
        if best is None:
            continue
        # edge ids of the path: pick, for each vertex pair, an outside edge if one exists (any parallel edge
        # between the same vertices reads the same window, since the letter determines the target vertex)
        fam = {int(c)}
        for item in best[1:]:
            u, v = item
            row = G[u]
            eid = int(row[0, v]) - 1
            if outside[eid]:
                fam.add(int(cls[eid]))
        rec = {'class': f'0x{c:05x}', 'cycle_length': len(best), 'family': sorted(f'0x{x:05x}' for x in fam),
               'family_size': len(fam), 'seconds': round(time.time() - t1, 1)}
        print(json.dumps(rec), flush=True)
        with open(out, 'a') as f:
            f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])
