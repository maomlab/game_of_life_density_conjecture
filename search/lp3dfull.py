"""Same LP as lp3dcut.py but all constraints at once, solved with HiGHS IPM (no crossover)."""
import sys, time, argparse
import numpy as np, scipy.sparse as sp
import highspy
from lp3dcut import enum_window, gather

def build(a, b, T, partial=True, origin=None):
    pats = enum_window(a, b, T, partial)
    N = len(pats); A = a * b
    pos = lambda i, j, s: s * A + j * a + i
    if origin is None:
        origin = (a // 2, b // 2, T // 2)
    val = ((pats >> pos(*origin)) & 1).astype(np.float64)
    dirs = []
    for (di, dj, ds) in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        Wi = [(i, j, s) for s in range(T - ds) for j in range(b - dj) for i in range(a - di)]
        k0 = gather(pats, [pos(i, j, s) for (i, j, s) in Wi])
        k1 = gather(pats, [pos(i + di, j + dj, s + ds) for (i, j, s) in Wi])
        keys, inv = np.unique(np.concatenate([k0, k1]), return_inverse=True)
        dirs.append((Wi, keys, inv[:N], inv[N:], (di, dj, ds)))
    offs = [1]
    for d in dirs:
        offs.append(offs[-1] + len(d[1]))
    nv = offs[-1]
    r = np.arange(N)
    rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for i, d in enumerate(dirs):
        rows += [r, r]; cols += [offs[i] + d[3], offs[i] + d[2]]; vals += [np.ones(N), -np.ones(N)]
    M = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    M.sum_duplicates(); M.eliminate_zeros()
    return pats, val, dirs, offs, nv, M, origin

def solve(a, b, T, partial=True, bound=30.0, solver="ipm", verbose=True):
    t0 = time.time()
    pats, val, dirs, offs, nv, M, origin = build(a, b, T, partial)
    N = len(pats)
    if verbose:
        print(f"window {a}x{b}x{T} partial={partial}: {N} patterns, {nv} vars, nnz={M.nnz} ({time.time()-t0:.1f}s)", flush=True)
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", solver)
    h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp()
    lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -bound); hi = np.full(nv, bound); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    Mc = M.tocsc()
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = Mc.indptr.astype(np.int32)
    lp.a_matrix_.index_ = Mc.indices.astype(np.int32)
    lp.a_matrix_.value_ = Mc.data
    h.passModel(lp)
    h.run()
    x = np.array(h.getSolution().col_value)
    viol = M @ x + val
    if verbose:
        print(f"  status {h.modelStatusToString(h.getModelStatus())}, c = {x[0]:.9f}, max viol {viol.max():.2e} ({time.time()-t0:.1f}s)", flush=True)
    return x[0], x, dict(pats=pats, val=val, dirs=dirs, offs=offs, M=M, origin=origin)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("a", type=int); ap.add_argument("b", type=int); ap.add_argument("T", type=int)
    ap.add_argument("--nopartial", action="store_true")
    ap.add_argument("--solver", default="ipm")
    args = ap.parse_args()
    c, x, info = solve(args.a, args.b, args.T, partial=not args.nopartial, solver=args.solver)
    print(f"RESULT window {args.a}x{args.b}x{args.T} partial={not args.nopartial}: LP value {c:.9f}")
