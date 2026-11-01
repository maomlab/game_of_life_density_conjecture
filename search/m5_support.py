"""Which transfer supports reach the single-phase value 8/15 on the 4x3 pair window?
The certificate with maximal supports (3x3x2 and 4x2x2 cells) is too large for the Lean kernel,
so we look for small supports (<= 12 cells, tables of 4096 entries) with the same LP value.
usage: python3 m5_support.py"""
import time
import numpy as np
import scipy.sparse as sp
from certlib import admissible_patterns, keys
from m5_lp import setup

K, L = 4, 3
W, cons, _ = setup(K, L, partial=True)
t0 = time.time()
PATS = admissible_patterns(W, cons)
print(f"|W|={len(W)} admissible patterns={len(PATS)} ({time.time() - t0:.0f}s)", flush=True)
IDX = {q: k for k, q in enumerate(W)}
COLS, ROWS = range(-(K // 2), K - K // 2), range(-(L // 2), L - L // 2)


def block(cols, rows):
    return [(i, j, t) for t in (0, 1) for j in rows for i in cols]


def lp_value(terms, bound=20.0):
    import highspy
    pats, N = PATS, len(PATS)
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
    val = ((pats >> IDX[(0, 0, 0)]) & 1).astype(float)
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
    return np.array(h.getSolution().col_value)[0], nv


E1, E2 = (1, 0, 0), (0, 1, 0)
S1 = (E1, block([-2, -1], ROWS))           # 12 cells
S2 = (E1, block([-1, 0], ROWS))
S3 = (E2, block([-2, -1, 0], [-1, 0]))
S4 = (E2, block([-1, 0, 1], [-1, 0]))
E1MAX = (E1, block([-2, -1, 0], ROWS))     # 18 cells
E2MAX = (E2, block(COLS, [-1, 0]))         # 16 cells
CONFIGS = {
    "S2+S4": [S2, S4],
    "S2+S3+S4": [S2, S3, S4],
    "S1+S2+S3+S4": [S1, S2, S3, S4],
    "E1max+S3+S4": [E1MAX, S3, S4],
    "S1+S2+E2max": [S1, S2, E2MAX],
    "max": [E1MAX, E2MAX],
}
if __name__ == "__main__":
    for name, terms in CONFIGS.items():
        t0 = time.time()
        v, nv = lp_value(terms)
        print(f"{name:14s} supports={[len(p) for _, p in terms]} vars={nv} LP={v:.9f} "
              f"(8/15={8/15:.9f}) {time.time() - t0:.0f}s", flush=True)
