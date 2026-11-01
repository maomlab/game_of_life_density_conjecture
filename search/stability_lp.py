"""Probe for a stability form of the conjecture: density <= 1/2 + kappa * activity, where activity
is the fraction of cell-steps at which a cell changes state.  The certificate LP is solved with the
objective P(origin) - kappa * [P(origin) != P(origin - e3)] on two-layer windows (all periods).
If its value is 1/2 for some kappa, every oscillator satisfies density <= 1/2 + kappa * activity.
usage: python3 stability_lp.py [shape] [kappa ...]"""
import sys
import time
import numpy as np
import scipy.sparse as sp
from certlib import admissible_patterns, keys
from st_shapes import window, SHAPES


def lp(W, cons, terms, pats, val, bound=20.0):
    import highspy
    N = len(pats)
    offs, nv = [], 1
    for d, pts in terms:
        offs.append(nv)
        nv += 1 << len(pts)
    r = np.arange(N)
    rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]
        cols += [o + keys(pats, W, pts, d), o + keys(pats, W, pts, (0, 0, 0))]
        vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(N, nv))
    A.sum_duplicates(); A.eliminate_zeros()
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    m = highspy.HighsLp(); m.num_col_ = nv; m.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -bound); hi = np.full(nv, bound); lo[0] = -inf; hi[0] = inf
    m.col_cost_ = cost; m.col_lower_ = lo; m.col_upper_ = hi
    m.row_lower_ = np.full(N, -inf); m.row_upper_ = -val
    m.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    m.a_matrix_.start_ = A.indptr.astype(np.int32); m.a_matrix_.index_ = A.indices.astype(np.int32)
    m.a_matrix_.value_ = A.data
    h.passModel(m); h.run()
    return np.array(h.getSolution().col_value)[0]


if __name__ == "__main__":
    shape = sys.argv[1] if len(sys.argv) > 1 else "3x3 / 3x3"
    kappas = [float(k) for k in sys.argv[2:]] or [0, 0.05, 0.1, 0.2, 0.3, 0.5, 1.0]
    W, cons, terms = window(*SHAPES[shape])
    pats = admissible_patterns(W, cons)
    idx = {q: k for k, q in enumerate(W)}
    live = ((pats >> idx[(0, 0, 0)]) & 1).astype(float)
    below = ((pats >> idx[(0, 0, -1)]) & 1).astype(float)
    flip = np.abs(live - below)
    print(f"{shape}: |W|={len(W)} patterns={len(pats)}", flush=True)
    for k in kappas:
        t0 = time.time()
        v = lp(W, cons, terms, pats, live - k * flip)
        print(f"  kappa={k:5.3f}: max density - kappa*activity = {v:.9f} ({time.time() - t0:.0f}s)",
              flush=True)
