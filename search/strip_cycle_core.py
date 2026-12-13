"""The cycle core of a window set (F.0, 2026-12-11): which classes read a cycle edge of the depth-d strip
graph of ALL of them together, iterated: drop the classes that read none and recompute.

Every round is rigorous at every depth (B.13(a), 2026-12-13; Lean: `GolDensity/StripCount.lean`): cut
each row at the columns with a window outside the current set within d + 1 rows; on each segment the
extension skeleton of the current set is locally sound, so the segment is a path of its plain product
read from the start state, and a rank (topological order of the strong components) bounds the windows
off cycles per segment.  So windows outside the next set occur boundedly often per row, by induction
over the rounds, and the depth may change between rounds.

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
    up = S.extension_skeleton(W, depth, 'up')
    if MAX_UP:
        S.skeleton_table(up)
        if up.K > MAX_UP:
            return None, {'too_large': True, 'up_states': int(up.K)}
    sk = S.product_skeleton(up, S.extension_skeleton(W, CORE_DD if CORE_DD is not None else depth, 'down'))
    S.skeleton_table(sk)
    if MAX_K and sk.K > MAX_K:
        return None, {'too_large': True, 'up_states': int(up.K) if hasattr(up, 'K') else None, 'K': int(sk.K)}
    PA = S.build_product_arrays(W, sk)
    st = np.flatnonzero((PA.kind == 0) & (PA.chi != 127))
    on = scc_mask(PA.nverts, PA.src[st], PA.dst[st])
    st = st[on]
    k = np.unique((PA.va[PA.src[st]].astype(np.int64) << 12) | (PA.vb[PA.src[st]].astype(np.int64) << 6)
                  | PA.c[st].astype(np.int64))
    return W[np.isin(key, k)], {'K': int(sk.K), 'nverts': int(PA.nverts), 'edges': int(len(PA.src))}


# MAX_UP=n (2026-12-13): stop when the upward extension automaton has more than n states (the up x down
# product and its graph are then far beyond memory; growth is about 25x per depth on 400 classes)
MAX_UP = int(os.environ.get('MAX_UP') or 0)
# MAX_K=n (2026-12-13): stop when the joint up x down skeleton has more than n states, before the product
# build (unit 109 stalled on memory: K = 7.06 M at depth 4 gives ~3e9 edges, ~200 GB in the Python build)
MAX_K = int(os.environ.get('MAX_K') or 0)
# CORE_DD=d (2026-12-13): the downward automaton at depth d instead of DEPTH (asymmetric (DEPTH, d) skeleton;
# any locally sound skeleton gives rigorous rounds, and (3, 1) is far smaller than (3, 3))
CORE_DD = int(os.environ['CORE_DD']) if os.environ.get('CORE_DD') else None


def main(depth, out, classes=None, rounds=50):
    depth, rounds = int(depth), int(rounds)
    adm = np.flatnonzero(pairwin.admissible_table())
    cls = ([int(c) for c in json.load(open(classes))] if classes else [int(c) for c in pairwin.classes(pairwin.admissible_table())])
    hist = []
    for r in range(rounds):
        t0 = time.time()
        W = np.intersect1d(pairwin.class_members(cls), adm)
        on, size = classes_on_cycles(W, depth)
        if on is None:
            rec = dict(round=r + 1, classes=len(cls), windows=int(len(W)), **size)
            print(json.dumps(rec), flush=True)
            hist.append(rec)
            json.dump({'depth': depth, 'rounds': hist, 'core': cls, 'fixpoint': False, 'too_large': True},
                      open(out, 'w'))
            return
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
