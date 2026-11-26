"""The half-boundary transport conjecture HB (ROADMAP, track B, 2026-11-26), tested by max-flow.

HB: in every period-2 configuration, #S(Q) - #D(Q) <= c * (number of orthogonal edges leaving Q) for
every finite Q, with c = 1/2.  By max-flow min-cut this says: every stator can send one unit to the
always-dead cells along orthogonal grid edges, at most c per edge, each dead cell absorbing at most
one.  On a torus with #S = #D the flow must be perfect.  Integer form: supply q at each stator, demand
q at each dead cell, capacity p on each grid edge, c = p / q.  This script reports, for each
configuration, the smallest c = p/q (q = 4) with a perfect flow.
usage (from search/): python3 half_flow.py"""
import sys
import os
import json
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'torus'))


def flow_value(A, B, p, q):
    R, C = A.shape
    S = (A & B).astype(bool)
    D = ((1 - A) & (1 - B)).astype(bool)
    n = R * C
    src, snk = n, n + 1
    rows, cols, caps = [], [], []
    idx = lambda r, c: (r % R) * C + (c % C)
    for r in range(R):
        for c in range(C):
            u = idx(r, c)
            for dr, dc in ((0, 1), (1, 0)):
                v = idx(r + dr, c + dc)
                rows += [u, v]; cols += [v, u]; caps += [p, p]
            if S[r, c]:
                rows.append(src); cols.append(u); caps.append(q)
            if D[r, c]:
                rows.append(u); cols.append(snk); caps.append(q)
    G = csr_matrix((np.array(caps, dtype=np.int32), (rows, cols)), shape=(n + 2, n + 2))
    G.sum_duplicates()
    return maximum_flow(G, src, snk).flow_value, q * int(S.sum())


def least_c(A, B, q=4, pmax=16):
    for p in range(0, pmax + 1):
        f, need = flow_value(A, B, p, q)
        if f == need:
            return p, q
    return None


def configurations():
    from gol_density import witnesses
    for name, w in witnesses.load().items():
        A, B, _ = witnesses.arrays(w)
        yield name, A.astype(np.int64), B.astype(np.int64)
    sys.argv = ['x']
    from p2_split import REPS
    from bg_defects import torus_to_square, step
    for rep in REPS:
        g = torus_to_square(*rep)
        yield f"torus cycle {rep}", g.astype(np.int64), step(g).astype(np.int64)
    d = json.load(open(os.path.join(os.path.dirname(__file__), '..', 'src', 'gol_density', 'data', 'h1_counterexamples.json')))
    for name, v in d.items():
        rows = v["rows"]
        A = np.array([[1 if ch in 'SX' else 0 for ch in r] for r in rows])
        B = np.array([[1 if ch in 'SY' else 0 for ch in r] for r in rows])
        yield name, A, B


if __name__ == '__main__':
    for name, A, B in configurations():
        S, D = int((A & B).sum()), int(((1 - A) & (1 - B)).sum())
        res = least_c(A, B)
        c = f"{res[0]}/{res[1]}" if res else "> 4"
        print(f"{name}: {A.shape[0]}x{A.shape[1]}, #S = {S}, #D = {D}: least edge capacity for a perfect flow c = {c}", flush=True)
