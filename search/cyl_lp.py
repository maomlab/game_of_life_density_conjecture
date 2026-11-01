"""Certificate LP for oscillators with a horizontal period a (Life on the cylinder Z_a x Z), for all
time periods at once.  a = 1 is the row-uniform case (elementary rule 22).  Cells are (i mod a, j, t)
for window rows j < k and generations t < T; a cell's eight neighbours are taken with wrap-around
in i, so for small a some neighbours coincide (counted with multiplicity).  Constraints at the top
and bottom rows of the window allow any values of the hidden cells.  Transfers along j and t.
A value of 1/2 proves the conjecture for all oscillators with a horizontal period dividing a.
usage: python3 cyl_lp.py a kxT [kxT ...]"""
import sys
import itertools
import numpy as np
import scipy.sparse as sp

MOORE = [(dx, dy) for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx, dy) != (0, 0)]


def solve(a, k, T, bound=20.0, single=False):
    import highspy
    cells = [(i, j, t) for t in range(T) for j in range(k) for i in range(a)]
    idx = {c: n for n, c in enumerate(cells)}
    n = len(cells)
    P = np.arange(1 << n, dtype=np.int64)
    bit = lambda c: (P >> idx[c]) & 1
    ok = np.ones(len(P), dtype=bool)
    for (i, j, t) in cells:
        if t == T - 1:
            continue
        nbs = [((i + dx) % a, j + dy, t) for dx, dy in MOORE]          # with multiplicity
        hidden = sorted({c for c in nbs if c[1] < 0 or c[1] >= k})
        good = np.zeros(len(P), dtype=bool)
        for fill in itertools.product((0, 1), repeat=len(hidden)):
            hv = dict(zip(hidden, fill))
            cnt = np.zeros(len(P), dtype=np.int64)
            for c in nbs:
                cnt += hv[c] if c in hv else bit(c)
            cur = bit((i, j, t))
            nxt = np.where(cur == 1, (cnt == 2) | (cnt == 3), cnt == 3).astype(np.int64)
            good |= nxt == bit((i, j, t + 1))
        ok &= good
    pats = P[ok]
    # density on the cylinder: average over the a cells of the origin's row (the LP has no
    # transfer along i, so the objective itself must be symmetric in i)
    if single:     # certificate form: one origin cell, plus a transfer along i (no wrap)
        val = ((pats >> idx[(0, k // 2, T - 1)]) & 1).astype(float)
        dirs = ((1, 0, 0), (0, 1, 0), (0, 0, 1)) if a > 1 else ((0, 1, 0), (0, 0, 1))
    else:
        val = sum(((pats >> idx[(i, k // 2, T - 1)]) & 1).astype(float) for i in range(a)) / a
        dirs = ((0, 1, 0), (0, 0, 1))
    terms = []
    for d in dirs:
        sup = [c for c in cells if (c[0] + d[0], c[1] + d[1], c[2] + d[2]) in idx]
        k0 = np.zeros(len(pats), dtype=np.int64); k1 = np.zeros(len(pats), dtype=np.int64)
        for m, c in enumerate(sup):
            k0 |= ((pats >> idx[c]) & 1) << m
            k1 |= ((pats >> idx[(c[0] + d[0], c[1] + d[1], c[2] + d[2])]) & 1) << m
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
    a = int(sys.argv[1])
    single = "--single" in sys.argv
    for k, T in [tuple(map(int, s.split("x"))) for s in sys.argv[2:] if "x" in s]:
        v, N = solve(a, k, T, single=single)
        print(f"horizontal period {a}, window {k}x{T}: patterns {N}, LP value {v:.9f}", flush=True)
