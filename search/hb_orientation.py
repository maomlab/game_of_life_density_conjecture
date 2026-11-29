"""HB as an orientation problem (ROADMAP track B, 2026-11-28).

HB for every finite Q <=> E(Q) <= #S + 2 #R + 3 #D for every finite Q <=> (Hakimi, compactness)
the orthogonal edges can be oriented with in-degree <= 1 at stators, 2 at rotors, 3 at dead cells.
On a torus the second form is a b-matching of edges to endpoints, solved by max-flow.  This
computes it for every period-2 orbit on tori <= NMAX cells and the 12 kinds, checks it against the
torus HB test, and reports the in-degree profile (at density 1/2 every cell must be saturated:
rotors 2-in-2-out, the ice rule).
usage (from search/): python3 hb_orientation.py NMAX"""
import sys
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

import hb_p2_data_rule as D


def orient(A, B):
    """Max-flow b-matching; returns (feasible, indegree array)."""
    R_, C_ = A.shape
    S = A & B; Dd = (1 - A) & (1 - B)
    cap = np.where(S == 1, 1, np.where(Dd == 1, 3, 2)).ravel()
    N = R_ * C_
    cell = np.arange(N).reshape(R_, C_)
    ends = np.concatenate([np.stack([cell.ravel(), np.roll(cell, -1, axis=1).ravel()], 1),
                           np.stack([cell.ravel(), np.roll(cell, -1, axis=0).ravel()], 1)])
    E = len(ends)
    src, snk = 0, 1 + E + N
    rows, cols, caps = [], [], []
    for e in range(E):
        rows += [src, 1 + e, 1 + e]; cols += [1 + e, 1 + E + ends[e, 0], 1 + E + ends[e, 1]]; caps += [1, 1, 1]
    for v in range(N):
        rows.append(1 + E + v); cols.append(snk); caps.append(int(cap[v]))
    G = csr_matrix((np.array(caps, dtype=np.int32), (rows, cols)), shape=(snk + 1, snk + 1))
    res = maximum_flow(G, src, snk)
    F = res.flow.tocsr()
    indeg = np.array([F[1 + E + v, snk] for v in range(N)]).reshape(R_, C_)
    return res.flow_value == E, indeg, cap.reshape(R_, C_)


def main(nmax):
    n, bad, prof, sat_half, n_half = 0, 0, Counter(), 0, 0
    for A, B in D.configs(nmax):
        A, B = A.astype(np.int64), B.astype(np.int64)
        ok, indeg, cap = orient(A, B)
        n += 1
        bad += not ok
        S = A & B; Dd = (1 - A) & (1 - B)
        if S.sum() == Dd.sum():
            n_half += 1
            sat_half += bool((indeg == cap).all())
        ty = np.where(S == 1, 'S', np.where(Dd == 1, 'D', 'R'))
        for t, d in zip(ty.ravel(), indeg.ravel()):
            prof[(t, int(d))] += 1
    print(f"{n} period-2 orbits (tori <= {nmax} cells and the 12 kinds): orientation found for {n - bad}, "
          f"none for {bad}; density 1/2: {n_half}, all cells saturated in {sat_half}", flush=True)
    print(f"  (type, in-degree) counts: {sorted(prof.items())}")


if __name__ == '__main__':
    main(int(sys.argv[1]))
