"""Discrepancy ratio of large random density-1/2 ground states (ROADMAP P.2; OS sec:ground (iii)).

rho(sigma) = max over sets Q of the torus with dQ != 0 of q(Q) / |dQ|, where q = 2 (1_S - 1_D).  HB
says rho <= 1; the companion note found rho <= 7/8 on the known non-frozen ground states.  If charge
fluctuations of random ground states were independent, rho would grow with the size (like sqrt(log n)
in the random-field Ising model) and eventually exceed 1: the first quantitative warning against HB.

rho is computed exactly by Dinkelbach's method: for lambda = a/b, max_Q q(Q) - lambda |dQ| is a
closure problem (min cut: source -> x with capacity b q+(x), x -> sink with b q-(x), each grid edge
a both ways); the maximizing Q gives the next lambda = q(Q)/|dQ|, until the maximum is 0.

Configurations:
  tiles: independent fair choices of the two 4 x 7 still-life patches X, Y (entropy_tiles.py), on
         tori of 7s x 4s tiles;
  slots: the 14 x 8 block of family (7,4) with independent aSb / S.S slots (entropy_rotor_slots.py),
         on tori of s x s blocks (needs the stored (7,4) cycles).
BOX=1 restricts Q to finite sets in an open box (edges leaving the box count): wrapping tight bands
(stator lines around the torus, rho = 1 trivially) are excluded.
usage (from search/): [BOX=1] python3 discrepancy_ratio.py tiles|slots SMAX [SAMPLES]"""
import sys
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

X = [".S.S..S", ".S.S.SS", ".S.S..S", ".S.SS.S"]
Y = [".S..S.S", ".SS.S.S", ".S..S.S", ".S.SS.S"]


def tiles(nr, nc, rng):
    pat = {0: np.array([[c == 'S' for c in r] for r in X], np.uint8),
           1: np.array([[c == 'S' for c in r] for r in Y], np.uint8)}
    A = np.block([[pat[int(rng.integers(2))] for _ in range(nc)] for _ in range(nr)])
    return A, A.copy()


def best_set(q, lam, wrap=True):
    """max_Q q(Q) - lam |dQ|, and a maximizing Q (boolean array): on the torus if wrap, else over the
    finite subsets of the box, with the edges leaving the box counted in dQ."""
    R, C = q.shape
    a, b = lam.numerator, lam.denominator
    N = R * C
    s, t = N, N + 1
    idx = np.arange(N).reshape(R, C)
    qp, qm = np.maximum(q, 0).ravel(), np.maximum(-q, 0).ravel()
    rows, cols, caps = [], [], []
    pos = np.flatnonzero(qp)
    rows += [s] * len(pos); cols += list(pos); caps += list(b * qp[pos])
    neg = np.flatnonzero(qm)
    rows += list(neg); cols += [t] * len(neg); caps += list(b * qm[neg])
    if wrap:
        for nb in (np.roll(idx, -1, 0), np.roll(idx, -1, 1)):
            u, v = idx.ravel(), nb.ravel()
            rows += list(u) + list(v); cols += list(v) + list(u); caps += [a] * (2 * N)
    else:
        for u, v in ((idx[:-1, :], idx[1:, :]), (idx[:, :-1], idx[:, 1:])):
            u, v = u.ravel(), v.ravel()
            rows += list(u) + list(v); cols += list(v) + list(u); caps += [a] * (2 * len(u))
        outdeg = np.full((R, C), 0, np.int64)
        outdeg[0, :] += 1; outdeg[-1, :] += 1; outdeg[:, 0] += 1; outdeg[:, -1] += 1
        e = np.flatnonzero(outdeg.ravel())
        rows += list(e); cols += [t] * len(e); caps += list(a * outdeg.ravel()[e])
    G = sp.csr_matrix((np.array(caps, np.int64), (rows, cols)), shape=(N + 2, N + 2))
    G.sum_duplicates()
    res = maximum_flow(G, s, t)
    F = res.flow
    resid = (G - F).tocsr()
    resid.data = np.where(resid.data > 0, 1, 0)
    resid.eliminate_zeros()
    reach = breadth_first_order(resid, s, directed=True, return_predecessors=False)
    Q = np.zeros(N + 2, bool)
    Q[reach] = True
    Q = Q[:N].reshape(R, C)
    val = Fraction(int(b * qp.sum() - res.flow_value), b)
    return val, Q


def boundary(Q, wrap=True):
    if wrap:
        return int((Q != np.roll(Q, 1, 0)).sum() + (Q != np.roll(Q, 1, 1)).sum())
    P = np.pad(Q, 1)
    return int((P[1:, :] != P[:-1, :]).sum() + (P[:, 1:] != P[:, :-1]).sum())


def rho(A, B, wrap=True):
    q = 2 * ((A & B).astype(np.int64) - ((1 - A) & (1 - B)).astype(np.int64))
    assert not wrap or q.sum() == 0, "not density 1/2"
    lam = Fraction(0)
    while True:
        val, Q = best_set(q, lam, wrap)
        if val <= 0:
            return lam, Qbest
        Qbest = Q
        lam = Fraction(int(q[Q].sum()), boundary(Q, wrap))


def main(kind, smax, samples=4, wrap=True):
    rng = np.random.default_rng(1)
    if kind == 'slots':
        import entropy_rotor_slots as ER
        XA, XB = ER.block()
    for s_ in range(1, smax + 1):
        out = []
        for _ in range(samples):
            if kind == 'tiles':
                A, B = tiles(7 * s_, 4 * s_, rng)
            else:
                A, B = ER.build(XA, XB, (s_, s_ * 7 // 4 or 1), lambda *x: rng.random() < 0.5)
                assert ER.ok(A, B)
            r, Q = rho(A, B, wrap)
            out.append((r, int(Q.sum()), boundary(Q, wrap)))
        R, C = A.shape
        print(f"{kind} {R} x {C} {'torus' if wrap else 'box'}: rho = {[str(r) for r, _, _ in out]}  (max {float(max(o[0] for o in out)):.4f}; "
              f"maximizing |Q|, |dQ| = {[(n, d) for _, n, d in out]})", flush=True)


if __name__ == '__main__':
    import os
    main(sys.argv[1], int(sys.argv[2]), *(int(x) for x in sys.argv[3:4]), wrap=os.environ.get('BOX') != '1')
