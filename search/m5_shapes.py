"""Single-phase period-2 LP on non-rectangular pair windows.
Goal: the smallest window whose LP value is 8/15 (the best single-phase density found on tori),
so that a Lean certificate for the exact answer to Elkies' question becomes affordable
(the DFS checker costs ~2^|W| leaves).
usage: python3 m5_shapes.py [name ...]"""
import sys
import time
import numpy as np
import scipy.sparse as sp
from certlib import OFFSETS, admissible_patterns, keys


def window(layer0, layer1):
    W = [(i, j, 0) for (i, j) in layer0] + [(i, j, 1) for (i, j) in layer1]
    Ws = set(W)
    cons = []
    for (i, j, t) in W:
        if (i, j, 1 - t) not in Ws:          # the rule needs its target cell in the window
            continue
        vis = [o for o in OFFSETS if (i + o[0], j + o[1], t) in Ws]
        cons.append(('life' if t == 0 else 'lifew', (i, j, t), vis))
    terms = []
    for d in ((1, 0, 0), (0, 1, 0)):
        sup = [q for q in W if (q[0] + d[0], q[1] + d[1], q[2]) in Ws]
        terms.append((d, sup))
    return W, cons, terms


def lp_value(W, cons, terms, bound=20.0):
    import highspy
    t0 = time.time()
    pats = admissible_patterns(W, cons)
    idx = {q: k for k, q in enumerate(W)}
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
    val = ((pats >> idx[(0, 0, 0)]) & 1).astype(float)
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -bound); hi = np.full(nv, bound); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32)
    lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    return np.array(h.getSolution().col_value)[0], N, nv, time.time() - t0


def rect(cols, rows):
    return [(i, j) for j in rows for i in cols]


R43 = rect(range(-2, 2), range(-1, 2))
R33 = rect(range(-1, 2), range(-1, 2))
SHAPES = {
    "4x3 minus left corners": (
        [c for c in R43 if c not in ((-2, -1), (-2, 1))],) * 2,
    "4x3 minus right corners": (
        [c for c in R43 if c not in ((1, -1), (1, 1))],) * 2,
    "4x3 minus 4 corners": (
        [c for c in R43 if c not in ((-2, -1), (-2, 1), (1, -1), (1, 1))],) * 2,
    "layer0 4x3, layer1 3x3": (R43, R33),
    "layer0 3x3, layer1 4x3": (R33, R43),
    "3x3 plus (-2,0) both layers": (R33 + [(-2, 0)],) * 2,
    "3x3 plus (-2,0),(2,0)": (R33 + [(-2, 0), (2, 0)],) * 2,
}

C3 = ((-1, -1), (-1, 1), (1, -1), (1, 1))
SHAPES2 = {
    "L0 4x3, L1 3x3 minus corners": (R43, [c for c in R33 if c not in C3]),
    "L0 4x3, L1 2x3 (cols -1,0)": (R43, rect(range(-1, 1), range(-1, 2))),
    "L0 4x3, L1 2x3 (cols 0,1)": (R43, rect(range(0, 2), range(-1, 2))),
    "L0 4x3, L1 3x3 cols -2..0": (R43, rect(range(-2, 1), range(-1, 2))),
    "L0 4x3 minus (-2,+-1), L1 3x3": ([c for c in R43 if c not in ((-2, -1), (-2, 1))], R33),
    "L0 4x3 minus (1,+-1), L1 3x3": ([c for c in R43 if c not in ((1, -1), (1, 1))], R33),
    "L0 4x3, L1 3x2 rows -1,0": (R43, rect(range(-1, 2), range(-1, 1))),
}
SHAPES.update(SHAPES2)

if __name__ == "__main__":
    names = sys.argv[1:] or list(SHAPES)
    for name in names:
        l0, l1 = SHAPES[name]
        W, cons, terms = window(l0, l1)
        v, N, nv, dt = lp_value(W, cons, terms)
        print(f"{name:30s} |W|={len(W)} patterns={N} vars={nv} LP={v:.9f} "
              f"(8/15={8 / 15:.9f}) {dt:.0f}s", flush=True)
