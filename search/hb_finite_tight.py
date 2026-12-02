"""Finite tight sets in density-1/2 ground states (paper/height_functions_period2, q:finitetight;
2026-12-01).

At density 1/2 every saturated orientation has indeg = cap at every cell, so Q is tight
(q(Q) = |dQ|, equivalently e(Q) = cap(Q)) iff no edge enters Q.  The minimal tight set containing
x is the set of ancestors of x (cells with a directed path to x), the same in every saturated
orientation.  A tight set lying in a disc is a finite tight set of the planar lift, so: orient the
torus once, lift the orientation periodically to an m x m block of copies, and compute the
ancestors of each cell of the central copy inside the block.  Ancestors that stay away from the
block's border are a finite planar tight set.
usage (from search/): python3 hb_finite_tight.py [MAXCELLS [M]]"""
import sys
import time
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

import hb_p2_data_rule as D


def orient_edges(A, B):
    """A saturated orientation: (heads, tails) arrays over the 2RC torus edges (h edges first)."""
    R, C = A.shape
    S = A & B; Dd = (1 - A) & (1 - B)
    cap = np.where(S == 1, 1, np.where(Dd == 1, 3, 2)).ravel()
    N = R * C
    cell = np.arange(N).reshape(R, C)
    ends = np.concatenate([np.stack([cell.ravel(), np.roll(cell, -1, 1).ravel()], 1),
                           np.stack([cell.ravel(), np.roll(cell, -1, 0).ravel()], 1)])
    E = len(ends)
    src, snk = 0, 1 + E + N
    rows = np.concatenate([np.zeros(E, int), 1 + np.arange(E), 1 + np.arange(E), 1 + E + np.arange(N)])
    cols = np.concatenate([1 + np.arange(E), 1 + E + ends[:, 0], 1 + E + ends[:, 1], np.full(N, snk)])
    caps = np.concatenate([np.ones(3 * E, np.int32), cap.astype(np.int32)])
    G = csr_matrix((caps, (rows, cols)), shape=(snk + 1, snk + 1))
    res = maximum_flow(G, src, snk)
    if res.flow_value != E:
        return None
    F = res.flow.tocsr()
    to0 = np.array([F[1 + e, 1 + E + ends[e, 0]] for e in range(E)]) > 0
    head = np.where(to0, ends[:, 0], ends[:, 1])
    tail = np.where(to0, ends[:, 1], ends[:, 0])
    return tail, head


def finite_tight(A, B, m=5):
    R, C = A.shape
    o = orient_edges(A, B)
    if o is None:
        return None
    tail, head = o
    # planar lift on an m x m block of copies: cell (i, j) of the block, i < mR, j < mC
    BR, BC = m * R, m * C
    ii, jj = np.meshgrid(np.arange(BR), np.arange(BC), indexing='ij')
    ii, jj = ii.ravel(), jj.ravel()
    base = (ii % R) * C + (jj % C)
    rev_src, rev_dst = [], []
    # horizontal edge of base cell b: b -> east neighbour (index e = b); vertical: e = N + b
    N = R * C
    for kind, (di, dj) in enumerate(((0, 1), (1, 0))):
        ok = (jj + dj < BC) & (ii + di < BR)
        u = (ii * BC + jj)[ok]; v = ((ii + di) * BC + (jj + dj))[ok]
        e = kind * N + base[ok]
        fwd = tail[e] == base[ok]            # edge points u -> v
        a = np.where(fwd, u, v); b = np.where(fwd, v, u)      # a -> b
        rev_src.append(b); rev_dst.append(a)                   # reversed graph: b -> a
    rs, rd = np.concatenate(rev_src), np.concatenate(rev_dst)
    Grev = csr_matrix((np.ones(len(rs)), (rs, rd)), shape=(BR * BC, BR * BC))
    border = (ii == 0) | (jj == 0) | (ii == BR - 1) | (jj == BC - 1)
    c0i, c0j = (m // 2) * R, (m // 2) * C
    sizes = []
    for x in range(N):
        xi, xj = divmod(x, C)
        s = (c0i + xi) * BC + (c0j + xj)
        anc = breadth_first_order(Grev, s, directed=True, return_predecessors=False)
        sizes.append(None if border[anc].any() else len(anc))
    return sizes


def main(maxcells=800, m=5):
    t0 = time.time()
    stats = Counter()
    examples = []
    for A, B in D.configs(30, half_only=True):
        if A.size > maxcells:
            continue
        A, B = A.astype(np.int64), B.astype(np.int64)
        sz = finite_tight(A, B, m)
        if sz is None:
            stats['no orientation'] += 1
            continue
        fin = [s for s in sz if s is not None]
        stats['tori'] += 1
        if fin:
            stats['with a finite tight set'] += 1
            if len(examples) < 5:
                examples.append((A.shape, min(fin), len(fin)))
    print(f"ground states <= {maxcells} cells, lift {m} x {m}: {dict(stats)} ({time.time() - t0:.0f}s)")
    for shp, mn, k in examples:
        print(f"  torus {shp}: {k} cells lie in finite tight sets, the smallest of size {mn}")


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 800, int(sys.argv[2]) if len(sys.argv) > 2 else 5)


def random_tori(ws=(4, 5, 6), samples=6, L=150, m=3, seed=2):
    """The same test on random density-1/2 tori: closed walks in the critical graph (as in
    hb_discrepancy)."""
    from collections import deque
    import p2_critical as PC
    import hb_discrepancy as HD
    rng = np.random.default_rng(seed)
    t0 = time.time()
    for w in ws:
        crit = PC.critical(w, verbose=False)
        comps, succ, lab = HD.components(crit)
        big = [k for k, (vs, V) in comps.items() if len(vs) > 4]
        stats = Counter()
        for i in range(samples):
            k = big[i % len(big)]
            vs, V = comps[k]
            start = vs[rng.integers(len(vs))]
            walk = [start]
            for _ in range(L):
                nxt = [v for v, _c in succ[walk[-1]] if lab[v] == k]
                walk.append(nxt[rng.integers(len(nxt))])
            prev = {walk[-1]: None}; dq = deque([walk[-1]])
            while start not in prev:
                u = dq.popleft()
                for v, _c in succ[u]:
                    if lab[v] == k and v not in prev:
                        prev[v] = u; dq.append(v)
            back = []; u = start
            while u != walk[-1]:
                back.append(u); u = prev[u]
            walk = walk + back[::-1][:-1] if back else walk[:-1]
            A, B = HD.to_config(crit, walk)
            sz = finite_tight(A.astype(np.int64), B.astype(np.int64), m)
            if sz is None:
                stats['no orientation'] += 1
                continue
            fin = [s for s in sz if s is not None]
            stats['finite tight set' if fin else 'none'] += 1
            if fin:
                print(f"    w = {w}, sample {i}: {len(fin)} cells in finite tight sets, smallest {min(fin)}")
        print(f"random {w} x ~{L} tori, lift {m} x {m}: {dict(stats)} ({time.time() - t0:.0f}s)", flush=True)
