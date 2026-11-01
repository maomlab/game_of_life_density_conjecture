"""Certificate LP for periodic orbits of a one-dimensional cellular automaton (space x time), all
time periods at once (roadmap: dimension reduction).  Configurations of Life that are constant
along rows evolve by elementary rule 22; more generally, Life configurations with a period vector
of length a reduce to a 1D automaton on 2^a states.  A value of exactly 1/2 proves the density
conjecture for the corresponding infinite family of oscillators.
usage: python3 eca_lp.py rule k T   (window: k cells wide, T generations)"""
import sys
import itertools
import numpy as np
import scipy.sparse as sp


def solve(rule, k, T, bound=20.0):
    import highspy
    cells = [(i, t) for t in range(T) for i in range(k)]
    idx = {c: n for n, c in enumerate(cells)}
    n = len(cells)
    P = np.arange(1 << n, dtype=np.int64)
    bit = lambda c: (P >> idx[c]) & 1
    ok = np.ones(len(P), dtype=bool)
    for (i, t) in cells:
        if t == 0:
            continue
        nb = [(i - 1, t - 1), (i, t - 1), (i + 1, t - 1)]
        known = [c for c in nb if c in idx]
        hidden = [j for j, c in enumerate(nb) if c not in idx]
        good = np.zeros(len(P), dtype=bool)
        for fill in itertools.product((0, 1), repeat=len(hidden)):
            v = [None, None, None]
            for j, c in enumerate(nb):
                if c in idx:
                    v[j] = bit(c)
            for j, f in zip(hidden, fill):
                v[j] = np.full(len(P), f, dtype=np.int64)
            out = (rule >> (4 * v[0] + 2 * v[1] + v[2])) & 1
            good |= out == bit((i, t))
        ok &= good
    pats = P[ok]
    origin = (k // 2, T - 1)
    val = ((pats >> idx[origin]) & 1).astype(float)
    terms = []
    for d in ((1, 0), (0, 1)):
        sup = [c for c in cells if (c[0] + d[0], c[1] + d[1]) in idx]
        k0 = np.zeros(len(pats), dtype=np.int64); k1 = np.zeros(len(pats), dtype=np.int64)
        for j, c in enumerate(sup):
            k0 |= ((pats >> idx[c]) & 1) << j
            k1 |= ((pats >> idx[(c[0] + d[0], c[1] + d[1])]) & 1) << j
        terms.append((len(sup), k0, k1))
    N = len(pats)
    offs, nv = [], 1
    for m, _, _ in terms:
        offs.append(nv); nv += 1 << m
    r = np.arange(N)
    rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (m, k0, k1), o in zip(terms, offs):
        rows += [r, r]; cols += [o + k1, o + k0]; vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(N, nv))
    A.sum_duplicates(); A.eliminate_zeros()
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -bound); hi = np.full(nv, bound); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    return np.array(h.getSolution().col_value)[0], N


if __name__ == "__main__":
    rule = int(sys.argv[1])
    for k, T in [tuple(map(int, a.split("x"))) for a in sys.argv[2:]]:
        v, N = solve(rule, k, T)
        print(f"rule {rule} window {k}x{T}: patterns {N}, LP value {v:.9f}", flush=True)
