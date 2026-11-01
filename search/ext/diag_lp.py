"""3x3x2 (or other box) LP with extra shift vectors (diagonals, space-time diagonals)."""
import sys, itertools, time
sys.path.insert(0, '..')
import numpy as np
from lp3dcut import enum_window, gather
from extlp import solve_pats
import extlp

def run(a, b, T, dirs, partial=True):
    pats = enum_window(a, b, T, partial)
    # filter dirs to those with non-empty sub-window
    ok = []
    for d in dirs:
        di, dj, ds = d
        Wi = [(i, j, s) for s in range(T) for j in range(b) for i in range(a)
              if 0 <= i + di < a and 0 <= j + dj < b and 0 <= s + ds < T]
        if Wi: ok.append(d)
    c, x, y, info = solve_pats_dirs(pats, a, b, T, ok)
    return c

def solve_pats_dirs(pats, a, b, T, dirs):
    import highspy, scipy.sparse as sp
    N = len(pats); A = a * b
    pos = lambda i, j, s: s * A + j * a + i
    origin = (a // 2, b // 2, T // 2)
    val = ((pats >> pos(*origin)) & 1).astype(np.float64)
    cols_l = []
    offs = [1]
    r = np.arange(N); rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (di, dj, ds) in dirs:
        Wi = [(i, j, s) for s in range(T) for j in range(b) for i in range(a)
              if 0 <= i + di < a and 0 <= j + dj < b and 0 <= s + ds < T]
        k0 = gather(pats, [pos(i, j, s) for (i, j, s) in Wi])
        k1 = gather(pats, [pos(i + di, j + dj, s + ds) for (i, j, s) in Wi])
        keys, inv = np.unique(np.concatenate([k0, k1]), return_inverse=True)
        o = offs[-1]; offs.append(o + len(keys))
        rows += [r, r]; cols += [o + inv[N:], o + inv[:N]]; vals += [np.ones(N), -np.ones(N)]
    nv = offs[-1]
    M = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    M.sum_duplicates(); M.eliminate_zeros()
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -30.); hi = np.full(nv, 30.); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    Mc = M.tocsc()
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = Mc.indptr.astype(np.int32); lp.a_matrix_.index_ = Mc.indices.astype(np.int32); lp.a_matrix_.value_ = Mc.data
    h.passModel(lp); h.run()
    x = np.array(h.getSolution().col_value)
    print(f"  dirs={dirs}: N={N} nv={nv} c={x[0]:.9f}", flush=True)
    return x[0], x, None, None

if __name__ == "__main__":
    base = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    sp_diag = [(1, 1, 0), (1, -1, 0)]
    st = [(1, 0, 1), (-1, 0, 1), (0, 1, 1), (0, -1, 1)]
    st2 = [(1, 1, 1), (1, -1, 1), (-1, 1, 1), (-1, -1, 1)]
    for name, dirs in [("base", base), ("base+diag", base + sp_diag), ("base+st", base + st),
                       ("all", base + sp_diag + st + st2)]:
        print(name); run(3, 3, 2, dirs)
