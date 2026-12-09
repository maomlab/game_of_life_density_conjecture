"""X.2 measurement (2026-12-11): how much exact reduction the product graph's bisimulation gives.

On the cycle edges of a union's depth-4 product graph (SCC_ONLY), compute
  * the coarsest FORWARD bisimulation: vertices u ~ u' if they carry the same multiset of
    (edge label, class of target), where the edge label is the weight form (chi(b), k, TOP c, kk, BOT c).
    Merging a class keeps the feasible (phi, psi) set (h descends by max over the class, lifts by copy),
    so eta and every certificate are unchanged [structure note prop:windowmerge];
  * the same BACKWARD (in-edges; h descends by min), and the two alternated to a fixpoint;
  * degree statistics for series reduction (vertices with in- or out-degree one).
Reports vertices / rows before and after (rows = distinct (class src, label, class dst) triples).
usage: [DEPTH=4] python3 search/strip_bisim.py OUT.jsonl CLASSES.json [EXTRA_HEX+...]"""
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

P1, P2 = np.uint64(1000003), np.uint64(998244353)


def refine(cls, src, dst, lab):
    """One round: new class of u = (cls[u], hash of the set {(lab[e], cls[dst[e]]) : src[e] = u})."""
    n = len(cls)
    key = lab.astype(np.uint64) * np.uint64(1 << 32) + cls[dst].astype(np.uint64)
    o = np.lexsort((key, src))
    s, kk = src[o], key[o]
    keep = np.r_[True, (s[1:] != s[:-1]) | (kk[1:] != kk[:-1])]
    s, kk = s[keep], kk[keep]
    # order-dependent hash of each vertex's sorted key list (vectorized via positional weights)
    pos = np.arange(len(s)) - np.searchsorted(s, s)          # index within the vertex's list
    with np.errstate(over='ignore'):
        mix = (kk * np.uint64(0x9E3779B97F4A7C15)) ^ (pos.astype(np.uint64) * P2 + P1)
        mix ^= mix >> np.uint64(29)
        mix *= np.uint64(0xBF58476D1CE4E5B9)
        mix ^= mix >> np.uint64(32)
    h1 = np.zeros(n, dtype=np.uint64)
    h2 = np.zeros(n, dtype=np.uint64)
    np.add.at(h1, s, mix)
    with np.errstate(over='ignore'):
        np.bitwise_xor.at(h2, s, mix * P1 + kk)
    deg = np.bincount(s, minlength=n)
    sig = np.stack([cls.astype(np.uint64), h1, h2, deg.astype(np.uint64)], axis=1)
    _, new = np.unique(sig, axis=0, return_inverse=True)
    return new.ravel().astype(np.int64)


def coarsest(src, dst, lab, n, start=None):
    cls = np.zeros(n, dtype=np.int64) if start is None else start
    nc = len(np.unique(cls))
    while True:
        cls = refine(cls, src, dst, lab)
        nc2 = cls.max() + 1
        if nc2 == nc:
            return cls
        nc = nc2


def nrows(cls, src, dst, lab):
    return len(np.unique(np.stack([cls[src], lab, cls[dst]], axis=1), axis=0))


def main(out, classes_json, extra=''):
    t0 = time.time()
    depth = int(os.environ.get('DEPTH', '4'))
    cl = [int(r) for r in json.load(open(classes_json))] + [int(x, 16) for x in extra.split('+') if x]
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(cl), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    PA = S.build_product_arrays(W, sk)
    n = PA.nverts
    print(f'K {sk.K}, product {n} vertices, {PA.nedges} edges ({time.time() - t0:.0f}s)', flush=True)
    st = np.flatnonzero(PA.kind == 0)
    s0, d0 = PA.src[st], PA.dst[st]
    _, lab0 = connected_components(sp.csr_matrix((np.ones(len(st)), (s0, d0)), shape=(n, n)), directed=True, connection='strong')
    sz = np.bincount(lab0)
    cyc = (lab0[s0] == lab0[d0]) & ((sz[lab0[s0]] > 1) | (s0 == d0))
    st = st[cyc]
    src, dst = PA.src[st].astype(np.int64), PA.dst[st].astype(np.int64)
    TOP, BOT = S._topbot()
    c = PA.c[st]
    lab_raw = np.stack([PA.chi[st].astype(np.int64), PA.k[st], TOP[c], PA.kk[st], BOT[c]], axis=1)
    _, lab = np.unique(lab_raw, axis=0, return_inverse=True)
    lab = lab.ravel().astype(np.int64)
    vs = np.unique(np.r_[src, dst])
    remap = np.full(n, -1, dtype=np.int64); remap[vs] = np.arange(len(vs))
    src, dst = remap[src], remap[dst]
    nv, m = len(vs), len(src)
    print(f'cycle part: {nv} vertices, {m} edges, {lab.max() + 1} distinct weight forms ({time.time() - t0:.0f}s)', flush=True)
    indeg, outdeg = np.bincount(dst, minlength=nv), np.bincount(src, minlength=nv)
    rec = dict(classes=classes_json, extra=extra, K=int(sk.K), nv=int(nv), m=int(m),
               indeg1=int((indeg == 1).sum()), outdeg1=int((outdeg == 1).sum()),
               both1=int(((indeg == 1) & (outdeg == 1)).sum()))
    # window-key start partition (C(a,b), b, k, kk) is implied: the forward bisimulation from one block
    fw = coarsest(src, dst, lab, nv)
    rec.update(fw_classes=int(fw.max() + 1), fw_rows=nrows(fw, src, dst, lab))
    print(f'forward bisimulation: {rec["fw_classes"]} classes, {rec["fw_rows"]} rows ({time.time() - t0:.0f}s)', flush=True)
    bw = coarsest(dst, src, lab, nv)
    rec.update(bw_classes=int(bw.max() + 1), bw_rows=nrows(bw, src, dst, lab))
    print(f'backward bisimulation: {rec["bw_classes"]} classes, {rec["bw_rows"]} rows ({time.time() - t0:.0f}s)', flush=True)
    # alternate: quotient by forward, then backward on the quotient graph, ...
    cur = np.arange(nv)
    S_, D_, L_ = src, dst, lab
    for it in range(6):
        for direction in ('fw', 'bw'):
            nq = S_.max() + 1 if len(S_) else 0
            nq = max(nq, D_.max() + 1)
            q = coarsest(S_, D_, L_, nq) if direction == 'fw' else coarsest(D_, S_, L_, nq)
            cur = q[cur]
            tri = np.unique(np.stack([q[S_], L_, q[D_]], axis=1), axis=0)
            S_, L_, D_ = tri[:, 0], tri[:, 1], tri[:, 2]
        print(f'  alternate round {it}: {cur.max() + 1} classes, {len(S_)} rows', flush=True)
        if it and cur.max() + 1 == rec.get('alt_classes'):
            break
        rec.update(alt_classes=int(cur.max() + 1), alt_rows=int(len(S_)))
    rec['secs'] = round(time.time() - t0)
    print(rec, flush=True)
    with open(out, 'a') as fh:
        fh.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])
