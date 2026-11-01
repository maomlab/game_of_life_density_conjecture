"""Period-2 oscillators, AVERAGE density of the two phases.  Pair window k x l x {0,1},
constraints life (0 -> 1) and lifew (1 -> 0), spatial terms e1, e2 plus a time term that
averages the value cell over the two phases."""
import sys, time
import numpy as np
from certlib import *
import highspy, scipy.sparse as sp

def setup(k, l, partial=True):
    cells = [(i, j) for j in range(l) for i in range(k)]
    oi, oj = k // 2, l // 2
    W = [(i - oi, j - oj, t) for t in (0, 1) for (i, j) in cells]
    Ws = set(W)
    cons = []
    for (i, j, t) in W:
        vis = [o for o in OFFSETS if (i + o[0], j + o[1], t) in Ws]
        if not partial and len(vis) < 8:
            continue
        cons.append(('life' if t == 0 else 'lifew', (i, j, t), vis))
    terms = [((1, 0, 0), [q for q in W if q[0] < k - 1 - oi]),
             ((0, 1, 0), [q for q in W if q[1] < l - 1 - oj])]
    return W, cons, terms

def solve(W, cons, terms, bound=30.0):
    t0 = time.time()
    pats = admissible_patterns(W, cons)
    idx = {q: k for k, q in enumerate(W)}
    N = len(pats)
    offs, nv = [], 1
    for d, pts in terms:
        offs.append(nv); nv += 1 << len(pts)
    r = np.arange(N)
    rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]; cols += [o + keys(pats, W, pts, d), o + keys(pats, W, pts, (0, 0, 0))]
        vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    A.sum_duplicates(); A.eliminate_zeros()
    val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(float)
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -float(bound)); hi = np.full(nv, float(bound)); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    x = np.array(h.getSolution().col_value)
    print(f"|W|={len(W)} patterns={N} vars={nv} LP c={x[0]:.9f} ({time.time()-t0:.1f}s)", flush=True)
    return x, pats, offs, A, val

if __name__ == "__main__":
    k, l = int(sys.argv[1]), int(sys.argv[2])
    W, cons, terms = setup(k, l)
    solve(W, cons, terms)
