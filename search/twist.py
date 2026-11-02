"""Oscillators invariant under a twisted translation s = (a, b) (roadmap E2).

With g = gcd(a, b) and s' = s / g, the classes of Z^2 / <s> are indexed by (d, m), where
d = b' i - a' j and m in Z_g.  The class (d, m) is represented by the cell d e + m s', where e is a
Bezout vector (b' e1 - a' e2 = 1); translations by e and s' move between representatives, and every
neighbour of a representative differs from the representative of its class by k s with |k| <= 8,
which GolDensity/General.lean accepts (perEq).  The window is 2 generations of the representatives
with |d| <= D.  With period2=True (oscillators of period dividing 2) every representative of
generation 0 also carries a lifeBack constraint, whose target is the representative below it in
generation -1 (= generation 1).  With split=k the transfer along e is a sum of tables, each on
the representatives d, ..., d+k-1 of both generations (exactly 1/2 for (4, 1) with D = 5 and k = 6,
with far smaller tables than a single transfer on all cells).
usage: python3 twist.py a b [D] [p2]"""
import math
import sys
import numpy as np
import scipy.sparse as sp
from gcert_export import OFFS, admissible
from certlib import keys

KMAX = 8


def bezout(a1, b1):
    for e1 in range(-12, 13):
        for e2 in range(-12, 13):
            if b1 * e1 - a1 * e2 == 1:
                return min(((x, y) for x in range(-12, 13) for y in range(-12, 13)
                            if b1 * x - a1 * y == 1), key=lambda v: (abs(v[0]) + abs(v[1]), v))
    raise ValueError("no Bezout vector")


def twist_window(a, b, D=None, period2=False, split=None):
    g = math.gcd(a, b)
    a1, b1 = a // g, b // g
    e = bezout(a1, b1)
    if D is None:
        D = abs(a1) + abs(b1) + 1
    rep = {(d, m): (d * e[0] + m * a1, d * e[1] + m * b1) for d in range(-D, D + 1) for m in range(g)}

    def cls(i, j):
        d = b1 * i - a1 * j
        r = (i - d * e[0], j - d * e[1])                      # a multiple of s'
        mt = r[0] // a1 if a1 != 0 else r[1] // b1
        assert (r[0], r[1]) == (mt * a1, mt * b1)
        return d, mt % g

    order = sorted(rep, key=lambda dm: (dm[0], dm[1]))
    W = [(rep[dm][0], rep[dm][1], t) for t in (-1, 0) for dm in order]
    Wi = {q: n for n, q in enumerate(W)}
    cons = []
    for dm in order:
        bi, bj = rep[dm]
        vis, ivp = [], []
        for (dx, dy) in OFFS:
            c = cls(bi + dx, bj + dy)
            if c in rep:
                wi, wj = rep[c]
                di, dj = bi + dx - wi, bj + dy - wj           # = k s
                k = di // a if a != 0 else dj // b
                assert (di, dj) == (k * a, k * b) and abs(k) <= KMAX, (s, k)
                vis.append((dx, dy))
                ivp.append((wi, wj, -1))
        cons.append(((bi, bj, -1), vis, ivp, (bi, bj, 0)))
        if period2:                                           # F(generation 0) = generation -1
            cons.append(((bi, bj, 0), vis, [(wi, wj, 0) for (wi, wj, _) in ivp], (bi, bj, -1)))
    terms = []
    for d in [(e[0], e[1], 0)] + ([(a1, b1, 0)] if g > 1 else []) + [(0, 0, 1)]:
        sup = [q for q in W if (q[0] + d[0], q[1] + d[1], q[2] + d[2]) in Wi]
        if not sup:
            continue
        if split and d == (e[0], e[1], 0) and g == 1:
            for m in range(-D, D - split + 1):         # cells d in [m, m + split - 1], both generations
                part = [q for q in sup if m <= b1 * q[0] - a1 * q[1] < m + split]
                terms.append((d, part))
        else:
            terms.append((d, sup))
    return W, cons, terms, e


def lp_value(W, cons, terms):
    import highspy
    pats = admissible(W, cons)
    idx = {q: k for k, q in enumerate(W)}
    N = len(pats)
    offs, nv = [], 1
    for d, pts in terms:
        offs.append(nv)
        nv += 1 << len(pts)
    r = np.arange(N)
    rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]; cols += [o + keys(pats, W, pts, d), o + keys(pats, W, pts, (0, 0, 0))]
        vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(N, nv))
    A.sum_duplicates(); A.eliminate_zeros()
    val = ((pats >> idx[(0, 0, 0)]) & 1).astype(float)
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -20.0); hi = np.full(nv, 20.0); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    return np.array(h.getSolution().col_value)[0], N


if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    D = int(sys.argv[3]) if len(sys.argv) > 3 else None
    p2 = len(sys.argv) > 4 and sys.argv[4] == 'p2'
    W, cons, terms, e = twist_window(a, b, D, period2=p2)
    v, N = lp_value(W, cons, terms)
    print(f"s=({a},{b}){' period 2' if p2 else ''} e={e} |W|={len(W)} patterns={N} LP={v:.9f}", flush=True)
