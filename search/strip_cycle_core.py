"""The cycle core of a window set (F.0, 2026-12-11): which classes read a cycle edge of the depth-d strip
graph of ALL of them together, iterated: drop the classes that read none and recompute.

Round 1 is rigorous at every depth: a strip transition is a start-to-terminal walk of the depth-d product
graph of W (or, at depth 0, a walk of the plain window graph: letter pairs (l, m) -> (m, r)), which
passes an edge off every cycle at most once; so a class with no window on a cycle has frequency 0 in every
configuration with windows in W.  Later rounds are rigorous at depth 0 (the graph of a subset is a
subgraph, and a walk of the full graph that uses the dropped edges a bounded number of times splits into
a bounded number of walks of the smaller graph).  At depth >= 1 the extension skeleton depends on W, so
later rounds measure the size of the problem but are not a proof.

usage: python3 search/strip_cycle_core.py DEPTH OUT.json [CLASSES.json (default: all admissible)] [MAX_ROUNDS]"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def scc_mask(n, src, dst):
    _, lab = connected_components(sp.csr_matrix((np.ones(len(src)), (src, dst)), shape=(n, n)),
                                  directed=True, connection='strong')
    sz = np.bincount(lab, minlength=n)
    return (lab[src] == lab[dst]) & ((sz[lab[src]] > 1) | (src == dst))


def classes_on_cycles(W, depth):
    """Window codes of W that occur on a cycle edge, and the graph size."""
    W = np.asarray(W, dtype=np.int64)
    trip = np.array([S.window_letters(int(w)) for w in W], dtype=np.int64).reshape(-1, 3)
    key = (trip[:, 0] << 12) | (trip[:, 1] << 6) | trip[:, 2]
    if depth == 0:
        on = scc_mask(4096, trip[:, 0] * 64 + trip[:, 1], trip[:, 1] * 64 + trip[:, 2])
        return W[on], {'nverts': 4096, 'edges': len(W)}
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    S.skeleton_table(sk)
    PA = S.build_product_arrays(W, sk)
    st = np.flatnonzero((PA.kind == 0) & (PA.chi != 127))
    on = scc_mask(PA.nverts, PA.src[st], PA.dst[st])
    st = st[on]
    k = np.unique((PA.va[PA.src[st]].astype(np.int64) << 12) | (PA.vb[PA.src[st]].astype(np.int64) << 6)
                  | PA.c[st].astype(np.int64))
    return W[np.isin(key, k)], {'K': int(sk.K), 'nverts': int(PA.nverts), 'edges': int(len(PA.src))}


def main(depth, out, classes=None, rounds=50):
    depth, rounds = int(depth), int(rounds)
    adm = np.flatnonzero(pairwin.admissible_table())
    cls = ([int(c) for c in json.load(open(classes))] if classes else [int(c) for c in pairwin.classes(pairwin.admissible_table())])
    hist = []
    for r in range(rounds):
        t0 = time.time()
        W = np.intersect1d(pairwin.class_members(cls), adm)
        on, size = classes_on_cycles(W, depth)
        keep = sorted(int(c) for c in np.unique(pairwin.canon_table()[on]))
        rec = dict(round=r + 1, classes=len(cls), windows=int(len(W)), on_cycle_classes=len(keep), **size,
                   seconds=round(time.time() - t0, 1))
        print(json.dumps(rec), flush=True)
        hist.append(rec)
        done = len(keep) == len(cls)
        cls = keep
        json.dump({'depth': depth, 'rounds': hist, 'core': cls, 'fixpoint': done}, open(out, 'w'))
        if done:
            break


if __name__ == '__main__':
    main(*sys.argv[1:])
