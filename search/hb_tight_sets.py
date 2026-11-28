"""Tight sets of HB on density-1/2 configurations (ROADMAP, track B focus item 2, 2026-11-28).

On a torus with #S = #D, HB with c = 1/2 means a perfect flow: every stator sends 2 half-units,
every dead cell absorbs 2, every orthogonal edge carries at most 1 net.  A set Q of cells is tight
(2 (#S - #D)(Q) = number of orthogonal edges leaving Q) iff every edge leaving Q carries 1 outward,
iff no edge of the residual graph leaves Q.  So the tight sets are the closed sets of the residual
graph (for any perfect flow), and the minimal nonempty tight sets are the closures of single
strongly connected components.  For each configuration this reports the residual components,
and the smallest proper tight sets with positive excess (those that make c = 1/2 necessary):
size, excess, boundary, bounding box, and a picture of the smallest one.
Configurations: the density-1/2 orbits of tori <= NMAX cells (cached p2dump) and the 12 kinds.
usage (from search/): python3 hb_tight_sets.py NMAX"""
import sys
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, connected_components

import hb_p2_data_rule as D


def residual_components(A, B):
    R, C = A.shape
    n = R * C
    S = ((A & B) == 1).ravel()
    Dd = (((1 - A) & (1 - B)) == 1).ravel()
    idx = np.arange(n).reshape(R, C)
    u = np.concatenate([idx.ravel(), idx.ravel()])
    v = np.concatenate([np.roll(idx, -1, 1).ravel(), np.roll(idx, -1, 0).ravel()])
    src, snk = n, n + 1
    rows = np.concatenate([u, v, np.full(S.sum(), src), np.flatnonzero(Dd)])
    cols = np.concatenate([v, u, np.flatnonzero(S), np.full(Dd.sum(), snk)])
    caps = np.concatenate([np.ones(2 * len(u)), np.full(S.sum(), 2), np.full(Dd.sum(), 2)]).astype(np.int32)
    G = csr_matrix((caps, (rows, cols)), shape=(n + 2, n + 2))
    G.sum_duplicates()
    res = maximum_flow(G, src, snk)
    if res.flow_value != 2 * int(S.sum()):
        return None
    F = res.flow.tocsr()
    # net flow on each orthogonal edge u -> v (both orientations are separate arcs in G)
    g = np.asarray(F[u, v]).ravel() - np.asarray(F[v, u]).ravel()
    # residual cell arcs: u -> v if g < 1, v -> u if g > -1
    ru = np.concatenate([u[g < 1], v[g > -1]])
    rv = np.concatenate([v[g < 1], u[g > -1]])
    Rg = csr_matrix((np.ones(len(ru)), (ru, rv)), shape=(n, n))
    k, lab = connected_components(Rg, directed=True, connection='strong')
    return k, lab, Rg, S, Dd


def closure(Rg, start_nodes, n):
    seen = np.zeros(n, dtype=bool)
    stack = list(start_nodes)
    seen[stack] = True
    indptr, ind = Rg.indptr, Rg.indices
    while stack:
        x = stack.pop()
        for y in ind[indptr[x]:indptr[x + 1]]:
            if not seen[y]:
                seen[y] = True
                stack.append(y)
    return seen


def analyse(A, B):
    out = residual_components(A, B)
    if out is None:
        return None
    k, lab, Rg, S, Dd = out
    n = A.size
    R, C = A.shape
    best = None
    sets = []
    for comp in range(k):
        Q = closure(Rg, np.flatnonzero(lab == comp), n)
        size = int(Q.sum())
        if size == n:
            continue
        ex = int(S[Q].sum()) - int(Dd[Q].sum())
        Qg = Q.reshape(R, C)
        cut = int((Qg & ~np.roll(Qg, -1, 1)).sum() + (Qg & ~np.roll(Qg, 1, 1)).sum() +
                  (Qg & ~np.roll(Qg, -1, 0)).sum() + (Qg & ~np.roll(Qg, 1, 0)).sum())
        assert 2 * ex == cut, "a closed set must be tight"
        if ex > 0:
            sets.append((size, ex, cut))
            if best is None or size < best[0]:
                best = (size, ex, cut, Qg)
    return k, sets, best


def picture(A, B, Qg):
    rows, cols = np.nonzero(Qg)
    r0, r1, c0, c1 = rows.min() - 1, rows.max() + 2, cols.min() - 1, cols.max() + 2
    R, C = A.shape
    out = []
    for r in range(r0, r1):
        line = ''
        for c in range(c0, c1):
            a, b, q = A[r % R, c % C], B[r % R, c % C], Qg[r % R, c % C]
            ch = 'S' if a and b else '.' if not a and not b else 'a' if a else 'b'
            line += ch.lower() if not q and ch == 'S' else ({'S': 'Q', '.': 'o', 'a': 'A', 'b': 'B'}[ch] if q else ch)
        out.append(line)
    return out


def main(nmax):
    shapes = Counter()
    nconf = ntight = 0
    examples = {}
    for A, B in D.configs(nmax, half_only=True):
        if A.size > 40000:
            continue
        r = analyse(A, B)
        if r is None:
            continue
        nconf += 1
        k, sets, best = r
        if best is None:
            continue
        ntight += 1
        size, ex, cut, Qg = best
        rows, cols = np.nonzero(Qg)
        key = (size, ex, cut, int(rows.max() - rows.min() + 1), int(cols.max() - cols.min() + 1))
        shapes[key] += 1
        examples.setdefault(key, (A, B, Qg))
    print(f"density-1/2 configurations with a perfect flow: {nconf}; with a proper tight set of positive excess: {ntight}")
    print("smallest such tight set (cells, excess, boundary edges, bounding box rows x cols): count")
    for key, c in sorted(shapes.items(), key=lambda t: (-t[1], t[0]))[:15]:
        print(f"  {key[0]} cells, excess {key[1]}, boundary {key[2]}, box {key[3]}x{key[4]}: {c}")
    for key in sorted(shapes, key=lambda t: -shapes[t])[:4]:
        A, B, Qg = examples[key]
        if Qg.sum() <= 60:
            print(f"  example {key}: (Q marked: Q stator, o dead, A/B rotors; s = stator outside Q)")
            for line in picture(A, B, Qg):
                print("     ", line)


if __name__ == '__main__':
    main(int(sys.argv[1]))
