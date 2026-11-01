"""Delsarte-type cuts for the period-2 pseudo-measure LP: positive definiteness PLUS the sign
condition (roadmap E5, second test).

pd_cuts.py asks whether the feature correlations of a pseudo-measure mu have a positive
semidefinite block-Toeplitz completion, with the correlations at offsets outside the window left
free.  Delsarte's LP bound for codes and the Cohn-Elkies bound for sphere packing use two
conditions: positive definiteness and a sign condition (the distance distribution is
nonnegative; the auxiliary function is <= 0 beyond the exclusion radius).  The analogue here:
at every offset v the completed block must be the moment matrix of a genuine joint distribution
of the two sites' states, i.e. (i) its row and column for the constant monomial are the known
one-site moments, and (ii) the joint probabilities P(s_0 = a, s_v = b), linear in the block,
are nonnegative.  (For a measure the blocks at all offsets satisfy (i), (ii) and positive
definiteness.)

Separation: max t s.t. M(mu, Z) - t I >> 0, (i), (ii).  If t < 0, the dual (Y, lambda) gives the
linear cut g(mu) = <Y, M_known(mu)> + sum_v lambda_v . m(mu) >= 0, valid for every genuine
shift-invariant measure (weak duality) and violated by mu.
usage: python3 pd_delsarte.py k l L [rounds] [site|domino]"""
import sys
import time
import itertools
import numpy as np
import cvxpy as cp
from pd_cuts import build, solve_lp


def mobius(nv):
    """C[S, a]: coefficient of monomial S in the indicator of the state a (nv binary variables)"""
    m = 1 << nv
    C = np.zeros((m, m))
    for a in range(m):
        # indicator of a = prod_i (x_i if a_i else 1 - x_i) = sum over S superset of ones(a) ...
        ones = [i for i in range(nv) if (a >> i) & 1]
        zeros = [i for i in range(nv) if not (a >> i) & 1]
        for r in range(len(zeros) + 1):
            for T in itertools.combinations(zeros, r):
                S = sum(1 << i for i in ones) + sum(1 << i for i in T)
                C[S, a] += (-1) ** r
    return C


def separate(Cv, mvec, L, m, Cmob):
    box = [(i, j) for i in range(L) for j in range(L)]
    free, blocks, slots = {}, [], {}
    cons_extra, marg = [], []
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
                    Z = cp.Variable((m, m))
                    free[v] = Z
                    c1 = Z[0, :] == mvec
                    c2 = Z[:, 0] == mvec
                    c3 = Cmob.T @ Z @ Cmob >= 0
                    marg.append((v, c1, c2))
                    cons_extra += [c1, c2, c3]
                    row.append(Z)
        blocks.append(row)
    t = cp.Variable()
    M = cp.bmat(blocks)
    n = len(box) * m
    con = (M + M.T) / 2 - t * np.eye(n) >> 0
    prob = cp.Problem(cp.Maximize(t), [con] + cons_extra)
    prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
    Y = con.dual_value
    Yt = {}
    for v, pq in slots.items():
        Yt[v] = sum(Y[p * m:(p + 1) * m, q * m:(q + 1) * m] for p, q in pq)
    lam = sum(c1.dual_value + c2.dual_value for _, c1, c2 in marg) if marg else np.zeros(m)
    return t.value, Yt, lam, len(free)


def main(k, l, L, rounds=20, ftype="site"):
    t0 = time.time()
    N, B, obj, F, m = build(k, l, ftype)
    nv = int(np.log2(m))
    Cmob = mobius(nv)
    print(f"{k}x{l} pair window: {N} patterns, {len(F)} known offsets, {m} monomials "
          f"({time.time() - t0:.0f}s)", flush=True)
    cuts = []
    for r in range(rounds):
        val, mu = solve_lp(N, B, obj, cuts)
        Cv = {v: np.array([[F[v][a][b] @ mu for b in range(m)] for a in range(m)]) for v in F}
        mvec = Cv[(0, 0)][0, :]
        tmin, Yt, lam, nfree = separate(Cv, mvec, L, m, Cmob)
        # the cut as a linear function of the pattern weights; fix the sign of lam numerically
        cutY = np.zeros(N)
        for v, Y in Yt.items():
            for a in range(m):
                for b in range(m):
                    if abs(Y[a, b]) > 0:
                        cutY += Y[a, b] * F[v][a][b]
        mrow = [F[(0, 0)][0][b] for b in range(m)]
        cutL = sum(lam[b] * mrow[b] for b in range(m))
        g_plus, g_minus = (cutY + cutL) @ mu, (cutY - cutL) @ mu
        sign = 1 if abs(g_plus - tmin) < abs(g_minus - tmin) else -1
        cut = cutY + sign * cutL
        print(f"  round {r}: LP value {val:.6f}, best completion min eigenvalue {tmin:.3e} "
              f"({nfree} free offsets; dual check {cut @ mu:.3e}) ({time.time() - t0:.0f}s)",
              flush=True)
        if tmin > -1e-7:
            break
        cuts.append(cut / max(1e-12, np.abs(cut).max()))
    print(f"{k}x{l} pair window, {L}x{L} box, {ftype}, sign condition: value {val:.6f} "
          f"after {len(cuts)} cuts")


if __name__ == "__main__":
    k, l, L = map(int, sys.argv[1:4])
    rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 20
    ftype = sys.argv[5] if len(sys.argv) > 5 else "site"
    main(k, l, L, rounds, ftype)
