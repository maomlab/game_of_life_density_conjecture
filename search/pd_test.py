"""Positive-definiteness test for the period-2 pseudo-measures (roadmap E5).

The period-2 average LP on a k x l pair window (p2avg_lp.py) has as dual the pseudo-measures:
probability distributions mu on admissible window patterns whose marginals agree on translates
(mu(P|W' + d = a) = mu(P|W' = a) for the transfer supports W').  A genuine shift-invariant
measure has more structure: for local features phi_1..phi_m of a site, the correlation function
C_ab(v) = E[phi_a(0) phi_b(v)] is positive definite on Z^2, so on every L x L box the block
Toeplitz matrix M[(u,a),(w,b)] = C_ab(w - u) is positive semidefinite.  The pseudo-measure fixes
C_ab(v) only for offsets v at which both features fit in the window; the other entries are free.

This script solves   max E_mu[density]   over pseudo-measures mu  (the LP)  and over pseudo-measures
with such a PSD completion on an L x L box (an SDP).  A lower SDP value means that
positive-definiteness strengthens the local relaxation.
Features per site: 1, x0, x1, x0 x1 (the two phases of the pair).
usage: python3 pd_test.py k l L"""
import sys
import time
import numpy as np
import scipy.sparse as sp
import cvxpy as cp
from certlib import admissible_patterns, keys
from p2avg_lp import setup


def main(k, l, L):
    t0 = time.time()
    W, cons, terms = setup(k, l)
    pats = admissible_patterns(W, cons)
    idx = {q: n for n, q in enumerate(W)}
    N = len(pats)
    bit = lambda q: ((pats >> idx[q]) & 1).astype(np.float64)
    # marginal consistency: for every transfer and table key, mass(shifted) - mass(base) = 0
    rows, cols, vals, r0 = [], [], [], 0
    for d, pts in terms:
        k1, k0 = keys(pats, W, pts, d), keys(pats, W, pts, (0, 0, 0))
        n = 1 << len(pts)
        rows += [r0 + k1, r0 + k0]; cols += [np.arange(N)] * 2
        vals += [np.ones(N), -np.ones(N)]
        r0 += n
    B = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(r0, N))
    B.sum_duplicates(); B.eliminate_zeros()
    B = B[np.unique(B.nonzero()[0])]
    obj = 0.5 * (bit((0, 0, 0)) + bit((0, 0, 1)))
    cells = sorted({(q[0], q[1]) for q in W})
    feats = [lambda u: np.ones(N), lambda u: bit((*u, 0)), lambda u: bit((*u, 1)),
             lambda u: bit((*u, 0)) * bit((*u, 1))]
    m = len(feats)
    # known correlations: offsets v = w - u with u, w both window cells (canonical placement)
    known = {}
    for u in cells:
        for w in cells:
            v = (w[0] - u[0], w[1] - u[1])
            if v not in known:
                known[v] = (u, w)
    mu = cp.Variable(N, nonneg=True)
    base = [cp.sum(mu) == 1, B @ mu == 0]
    lp = cp.Problem(cp.Maximize(obj @ mu), base)
    lp.solve(solver=cp.CLARABEL)
    print(f"{k}x{l} pair window: patterns {N}, consistency rows {B.shape[0]}; "
          f"LP value {lp.value:.6f} ({time.time() - t0:.0f}s)", flush=True)
    # correlation entries
    C = {}
    for v, (u, w) in known.items():
        fu = [f(u) for f in feats]
        fw = [f(w) for f in feats]
        C[v] = [[(fu[a] * fw[b]) @ mu for b in range(m)] for a in range(m)]
    box = [(i, j) for i in range(L) for j in range(L)]
    free = {}
    blocks = []
    for u in box:
        row = []
        for w in box:
            v = (w[0] - u[0], w[1] - u[1])
            if v in C:
                row.append(cp.bmat(C[v]))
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
    M = cp.bmat(blocks)
    sdp = cp.Problem(cp.Maximize(obj @ mu), base + [(M + M.T) / 2 >> 0])
    sdp.solve(solver=cp.SCS, eps=1e-7, max_iters=200000)
    print(f"  with PSD completion on a {L}x{L} box ({len(box) * m}x{len(box) * m}, "
          f"{len(free)} free offsets): value {sdp.value:.6f}, status {sdp.status} "
          f"({time.time() - t0:.0f}s)", flush=True)


if __name__ == "__main__":
    main(*map(int, sys.argv[1:4]))
