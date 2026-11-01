"""Positive-definiteness cuts for the period-2 pseudo-measure LP (roadmap E5), by cutting planes.

Same relaxation as pd_test.py (pseudo-measures on a k x l pair window whose feature correlations
admit a positive semidefinite block-Toeplitz completion on an L x L box), but solved without a
large SDP: the LP over pseudo-measures is solved by HiGHS; for its optimum mu the small SDP
    max t  s.t.  M(mu, Z) - t I  >> 0     (Z: correlations at offsets not fixed by mu)
decides whether the correlations of mu extend.  If t < 0, the dual matrix Y (PSD, trace 1, zero on
the free offsets) gives the cut <Y, M(mu)> >= 0, which every genuine shift-invariant measure
satisfies and mu violates.  Cuts are added until the optimum extends.
Features: monomials in the two phases of a site ('site', 4) or of a horizontal domino
('domino', 16).
usage: python3 pd_cuts.py k l L [rounds] [site|domino]"""
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy
import cvxpy as cp
from certlib import admissible_patterns, keys
from p2avg_lp import setup


def build(k, l, ftype="site"):
    W, cons, terms = setup(k, l)
    pats = admissible_patterns(W, cons)
    idx = {q: n for n, q in enumerate(W)}
    N = len(pats)
    bit = lambda q: ((pats >> idx[q]) & 1).astype(np.float64)
    rows, cols, vals, r0 = [], [], [], 0
    for d, pts in terms:
        k1, k0 = keys(pats, W, pts, d), keys(pats, W, pts, (0, 0, 0))
        rows += [r0 + k1, r0 + k0]; cols += [np.arange(N)] * 2
        vals += [np.ones(N), -np.ones(N)]
        r0 += 1 << len(pts)
    B = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(r0, N))
    B.sum_duplicates(); B.eliminate_zeros()
    B = B[np.unique(B.nonzero()[0])]
    obj = 0.5 * (bit((0, 0, 0)) + bit((0, 0, 1)))
    cells = sorted({(q[0], q[1]) for q in W})
    if ftype == "site":        # monomials in x0(u), x1(u)
        offs = [(0, 0)]
    else:                      # "domino": monomials in the two phases of u and u + e1
        offs = [(0, 0), (1, 0)]
    vars_ = [(o, t) for o in offs for t in (0, 1)]
    monos = [[vars_[i] for i in range(len(vars_)) if (s >> i) & 1] for s in range(1 << len(vars_))]

    def feat(S, u):
        f = np.ones(N)
        for (o, t) in S:
            f = f * bit((u[0] + o[0], u[1] + o[1], t))
        return f
    places = [u for u in cells if all((u[0] + o[0], u[1] + o[1]) in cells for o in offs)]
    m = len(monos)
    known = {}
    for u in places:
        for w in places:
            v = (w[0] - u[0], w[1] - u[1])
            if v not in known:
                known[v] = (u, w)
    F = {v: [[feat(monos[a], u) * feat(monos[b], w) for b in range(m)] for a in range(m)]
         for v, (u, w) in known.items()}
    return N, B, obj, F, m


def solve_lp(N, B, obj, cuts):
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    inf = highspy.kHighsInf
    A = sp.vstack([B, sp.csr_matrix(np.ones((1, N)))] + [sp.csr_matrix(c[None, :]) for c in cuts]).tocsc()
    nb = B.shape[0]
    lo = np.concatenate([np.zeros(nb), [1.0], np.zeros(len(cuts))])
    hi = np.concatenate([np.zeros(nb), [1.0], np.full(len(cuts), inf)])
    lp = highspy.HighsLp(); lp.num_col_ = N; lp.num_row_ = A.shape[0]
    lp.col_cost_ = -obj; lp.col_lower_ = np.zeros(N); lp.col_upper_ = np.full(N, inf)
    lp.row_lower_ = lo; lp.row_upper_ = hi
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    mu = np.array(h.getSolution().col_value)
    return obj @ mu, mu


def separate(Cv, L, m):
    """max t with a PSD completion of M - t I; returns t and the cut coefficients Ytil[v]."""
    box = [(i, j) for i in range(L) for j in range(L)]
    free, blocks, slots = {}, [], {}
    for p, u in enumerate(box):
        row = []
        for q, w in enumerate(box):
            v = (w[0] - u[0], w[1] - u[1])
            if v in Cv:
                row.append(Cv[v])
                slots.setdefault(v, []).append((p, q))
            else:
                vn = (-v[0], -v[1])
                if v in free:
                    row.append(free[v])
                elif vn in free:
                    row.append(free[vn].T)
                else:
                    free[v] = cp.Variable((m, m))
                    row.append(free[v])
        blocks.append(row)
    t = cp.Variable()
    M = cp.bmat(blocks)
    n = len(box) * m
    con = (M + M.T) / 2 - t * np.eye(n) >> 0
    prob = cp.Problem(cp.Maximize(t), [con])
    prob.solve(solver=cp.SCS, eps=1e-9, max_iters=500000)
    Y = con.dual_value
    Yt = {}
    for v, pq in slots.items():
        Yt[v] = sum(Y[p * m:(p + 1) * m, q * m:(q + 1) * m] for p, q in pq)
    return t.value, Yt


def main(k, l, L, rounds=30, ftype="site"):
    t0 = time.time()
    N, B, obj, F, m = build(k, l, ftype)
    print(f"{k}x{l} pair window: {N} patterns, {B.shape[0]} consistency rows, {len(F)} known offsets "
          f"({time.time() - t0:.0f}s)", flush=True)
    cuts = []
    for r in range(rounds):
        val, mu = solve_lp(N, B, obj, cuts)
        Cv = {v: np.array([[F[v][a][b] @ mu for b in range(m)] for a in range(m)]) for v in F}
        tmin, Yt = separate(Cv, L, m)
        print(f"  round {r}: LP value {val:.6f}, min eigenvalue of best completion {tmin:.3e} "
              f"({time.time() - t0:.0f}s)", flush=True)
        if tmin > -1e-7:
            break
        cut = np.zeros(N)
        for v, Y in Yt.items():
            for a in range(m):
                for b in range(m):
                    if Y[a, b] != 0:
                        cut += Y[a, b] * F[v][a][b]
        viol = cut @ mu
        print(f"    cut <Y, M(mu)> = {viol:.3e}", flush=True)
        cuts.append(cut / max(1e-12, np.abs(cut).max()))
    print(f"{k}x{l} pair window, {L}x{L} box: value with PD cuts {val:.6f} after {len(cuts)} cuts")


if __name__ == "__main__":
    k, l, L = map(int, sys.argv[1:4])
    rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 30
    ftype = sys.argv[5] if len(sys.argv) > 5 else "site"
    main(k, l, L, rounds, ftype)
