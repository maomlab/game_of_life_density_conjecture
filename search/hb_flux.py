"""Flux sets of saturated HB orientations on density-1/2 tori (paper/height_functions_period2,
experiments E1 and E2; 2026-11-29).

On an R x C torus with #S = #D every valid orientation is saturated (in-degree 1 / 2 / 3 at
stators / rotors / dead cells).  Its flux vector is (Fv, Fh): Fv = net number of vertical edges
pointing down across the cut between row R-1 and row 0, Fh = net number of horizontal edges
pointing right across the cut between column C-1 and column 0.  For each configuration this
computes
  * the fractional flux polygon P (LP over fractional saturated orientations), exactly on the
    parity lattice: for each admissible Fv the interval of Fh;
  * the realizable set Phi (MIP feasibility at every lattice point of P with the right parity);
  * holes = points of P (right parity) not in Phi: a hole refutes the flux-polygon conjecture;
  * frozen axis directions (Fv or Fh constant on Phi), and for each frozen axis direction whether
    the minimal out-closed separating set of the cyclic cover projects injectively, i.e. whether a
    tight wrapping annulus explains the freezing (the frozen-directions conjecture).
usage (from search/): python3 hb_flux.py [MAXCELLS]"""
import sys
import time
from collections import Counter
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix

import hb_p2_data_rule as D
from hb_orientation import orient


def model(A, B):
    """Equality system for x_e in [0,1] (x = 1: edge points right / down)."""
    R, C = A.shape
    N = R * C
    S = (A & B).ravel() == 1
    Dd = ((1 - A) & (1 - B)).ravel() == 1
    cap = np.where(S, 1, np.where(Dd, 3, 2))
    idx = np.arange(N).reshape(R, C)
    tail = np.concatenate([idx.ravel(), idx.ravel()])
    head = np.concatenate([np.roll(idx, -1, 1).ravel(), np.roll(idx, -1, 0).ravel()])
    E = 2 * N
    M = lil_matrix((N, E))
    rhs = cap.astype(float).copy()
    for e in range(E):
        M[head[e], e] += 1          # x_e = 1: e points into its head
        M[tail[e], e] -= 1          # x_e = 0: e points into its tail (constant 1 moved to rhs)
        rhs[tail[e]] -= 1
    # flux functionals (as sum of x; flux = 2 sum x - count)
    fh = np.zeros(E); fv = np.zeros(E)
    for r in range(R):
        fh[idx[r, C - 1]] = 1                      # horizontal edge (r, C-1) -> (r, 0)
    for c in range(C):
        fv[N + idx[R - 1, c]] = 1                  # vertical edge (R-1, c) -> (0, c)
    return csr_matrix(M), rhs, fv, fh, R, C, head, tail


def lp_range(M, rhs, obj, extra=None):
    E = M.shape[1]
    Aeq, beq = M, rhs
    if extra is not None:
        from scipy.sparse import vstack
        Aeq = vstack([M, csr_matrix(extra[0].reshape(1, -1))]); beq = np.append(rhs, extra[1])
    lo = linprog(obj, A_eq=Aeq, b_eq=beq, bounds=(0, 1), method='highs')
    hi = linprog(-obj, A_eq=Aeq, b_eq=beq, bounds=(0, 1), method='highs')
    if lo.status != 0:
        return None
    return lo.fun, -hi.fun


def feasible(M, rhs, fv, fh, sv, sh):
    E = M.shape[1]
    from scipy.sparse import vstack
    Aeq = vstack([M, csr_matrix(fv.reshape(1, -1)), csr_matrix(fh.reshape(1, -1))])
    beq = np.append(rhs, [sv, sh])
    r = milp(np.zeros(E), constraints=LinearConstraint(Aeq, beq, beq), bounds=Bounds(0, 1),
             integrality=np.ones(E))
    return r.status == 0


def flux_set(A, B):
    M, rhs, fv, fh, R, C, head, tail = model(A, B)
    eps = 1e-7
    rv = lp_range(M, rhs, fv)
    if rv is None:
        return None
    P = {}
    for sv in range(int(np.ceil(rv[0] - eps)), int(np.floor(rv[1] + eps)) + 1):
        rh = lp_range(M, rhs, fh, (fv, sv))
        if rh is not None:
            P[sv] = (int(np.ceil(rh[0] - eps)), int(np.floor(rh[1] + eps)))
    # parity: flux = 2 sum x - count; sum x integer in every integer orientation
    pts, real = [], []
    for sv, (a, b) in P.items():
        for sh in range(a, b + 1):
            pts.append((sv, sh))
            if feasible(M, rhs, fv, fh, sv, sh):
                real.append((sv, sh))
    return P, pts, real, (R, C)


def cover_annulus(A, B, axis):
    """Frozen across cuts transverse to `axis` (axis 0: Fv frozen, horizontal annulus).  Builds a
    saturated orientation, unrolls the torus along `axis`, takes B = everything reachable from one
    fundamental band; returns (bounded, injective)."""
    ok, _, _ = orient(A, B)
    if not ok:
        return None
    if axis == 1:
        A, B = A.T.copy(), B.T.copy()
    R, C = A.shape
    N = R * C
    # orientation: recover from a max-flow b-matching solution via the MIP model (simplest: MIP)
    M, rhs, fv, fh, _, _, head, tail = model(A, B)
    r = milp(np.zeros(M.shape[1]), constraints=LinearConstraint(M, rhs, rhs), bounds=Bounds(0, 1),
             integrality=np.ones(M.shape[1]))
    x = np.round(r.x).astype(int)
    span = N // R + 2
    K = 3 * span
    succ = [[] for _ in range(N)]   # (target torus cell, band shift)
    for e in range(2 * N):
        t, h = tail[e], head[e]
        u, v = (t, h) if x[e] == 1 else (h, t)
        dshift = (1 if u == t else -1) if (e >= N and t // C == R - 1 and h // C == 0) else 0
        succ[u].append((v, dshift))

    def reach(seeds):
        seen = set(seeds); stack = list(seeds)
        while stack:
            c, k = stack.pop()
            for v, d in succ[c]:
                w = (v, k + d)
                if abs(k + d) > K:
                    return None
                if w not in seen:
                    seen.add(w); stack.append(w)
        return seen

    X = reach([(c, k) for c in range(N) for k in range(-K + span, 1)])
    if X is None or max(k for _, k in X) > span:
        return False, False
    Y = reach([(c, k) for c in range(N) for k in range(-span, K - span + 1) if (c, k) not in X])
    if Y is None:
        return False, False
    Bset = [ck for ck in Y if ck in X]
    proj = Counter(c for c, _ in Bset)
    return True, max(proj.values()) == 1 and len(proj) < N


def one(AB):
    A, B = AB
    res = flux_set(A, B)
    if res is None:
        return None
    P, pts, real, (R, C) = res
    holes = sorted(set(pts) - set(real))
    vs = {p[0] for p in real}; hs = {p[1] for p in real}
    dim = int(np.linalg.matrix_rank(np.array(real) - np.array(real[0]))) if len(real) > 1 else 0
    full = len(real) == (R + 1) * (C + 1)
    fr = {axis: cover_annulus(A, B, axis) for axis, vals in ((0, vs), (1, hs)) if len(vals) == 1}
    return (R, C), holes, real, dim, full, fr


def main(maxcells, workers=8):
    from multiprocessing import Pool
    t0 = time.time()
    n = nholes = nfull = 0
    dims = Counter(); frozen = Counter(); ann = Counter(); sizes = Counter()
    examples = []; frozen_ex = []
    todo = [(A, B) for A, B in D.configs(30, half_only=True) if A.size <= maxcells]
    with Pool(workers) as pool:
        for r in pool.imap_unordered(one, todo):
            if r is None:
                continue
            shape, holes, real, dim, full, fr = r
            n += 1
            nholes += bool(holes)
            nfull += full
            if holes and len(examples) < 5:
                examples.append((shape, sorted(real), holes))
            dims[dim] += 1
            sizes[len(real)] += 1
            for axis, ca in fr.items():
                frozen[axis] += 1
                ann[(axis, ca)] += 1
            if fr and len(frozen_ex) < 6:
                frozen_ex.append((shape, sorted(real)))
    print(f"{n} density-1/2 configurations (arrays <= {maxcells} cells), {time.time() - t0:.0f}s")
    print(f"  flux polygon with a hole (refutes the polygon conjecture): {nholes}")
    print(f"  flux set = the whole box [-C, C] x [-R, R] (parity lattice): {nfull}")
    print(f"  dimension of the realizable flux set: {dict(dims)}")
    print(f"  number of flux classes: {dict(sorted(sizes.items()))}")
    print(f"  frozen axis directions (0: Fv, 1: Fh): {dict(frozen)}")
    print(f"  frozen -> (bounded reach set, injective projection = tight annulus): {dict(ann)}")
    for ex in examples:
        print("  hole example:", ex)
    for ex in frozen_ex:
        print("  frozen example:", ex)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1000, int(sys.argv[2]) if len(sys.argv) > 2 else 8)
