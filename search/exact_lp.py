"""Exact rational certificates from an interior-point LP solution (active-set reconstruction,
as in exact332.py): IPM solution, tight rows, pivot entries solved exactly over Q with the other
table entries rounded to a grid 1/DEN, and an exact integer check of every admissible pattern."""
import time
import pickle
from fractions import Fraction as F
import numpy as np
import scipy.sparse as sp
import flint
from certlib import admissible_patterns, keys


def exact_cert(W, cons, terms, CSTAR, tol=1e-6, DEN=10 ** 7, out=None, pats=None, val=None,
               bounds=None):
    """bounds: optional (lo, hi) arrays for the table entries (a trust region); default +-20."""
    t0 = time.time()
    if pats is None:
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
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(N, nv))
    A.sum_duplicates(); A.eliminate_zeros()
    if val is None:                     # default objective: the origin cell
        val = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
    print(f"|W|={len(W)} patterns={N} vars={nv} ({time.time() - t0:.0f}s)", flush=True)

    import highspy
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    Ac = A.tocsc()
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -20.0); hi = np.full(nv, 20.0)
    if bounds is not None:
        lo[1:], hi[1:] = bounds
    lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val.astype(float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = Ac.indptr.astype(np.int32); lp.a_matrix_.index_ = Ac.indices.astype(np.int32)
    lp.a_matrix_.value_ = Ac.data
    h.passModel(lp); h.run()
    x = np.array(h.getSolution().col_value)
    print(f"IPM c = {x[0]:.12f} ({time.time() - t0:.0f}s)", flush=True)
    if CSTAR is None:                       # recognise the LP value as a small rational
        CSTAR = F(float(x[0])).limit_denominator(100000)
        print(f"rational guess c* = {CSTAR} (error {float(CSTAR) - x[0]:.2e})", flush=True)
        if abs(float(CSTAR) - x[0]) > 1e-9:
            print("no small rational matches the LP value; stopping")
            return False

    slack = -val - A @ x
    srt = np.sort(slack)
    print("slack quantiles", [f"{srt[int(q * (N - 1))]:.2e}" for q in (0, .001, .01, .05, .1, .5)])
    for thr in (1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4):
        print(f"  rows with slack < {thr:g}: {(slack < thr).sum()}")
    used = np.unique(A.indices)
    print(f"used columns {len(used)} of {nv}", flush=True)

    T = np.nonzero(slack < tol)[0]
    AT = A[T][:, 1:].tocsr()                         # h columns only
    cols_T = np.unique(AT.indices)                   # h entries that occur in tight rows
    ATd = AT[:, cols_T].toarray().astype(np.int64)
    print(f"tight rows {len(T)}, columns in them {len(cols_T)}", flush=True)
    p = 2 ** 31 - 1
    R = flint.nmod_mat(ATd.shape[0], ATd.shape[1], [int(v) % p for v in ATd.ravel()], p).rref()[0]
    piv = []
    for i in range(R.nrows()):
        for j in range(R.ncols()):
            if int(R[i, j]) != 0:
                piv.append(j)
                break
    piv = np.array(piv)
    RT = flint.nmod_mat(len(piv), ATd.shape[0],
                        [int(v) % p for v in ATd[:, piv].T.ravel()], p).rref()[0]
    prow = []
    for i in range(RT.nrows()):
        for j in range(RT.ncols()):
            if int(RT[i, j]) != 0:
                prow.append(j)
                break
    prow = np.array(prow)
    print(f"rank {len(piv)} ({time.time() - t0:.0f}s)", flush=True)
    # all h entries: rounded IPM values, then the pivot entries solved exactly
    hx = [F(int(round(x[1 + j] * DEN)), DEN) for j in range(nv - 1)]
    pivcols = cols_T[piv]
    freecols = np.setdiff1d(cols_T, pivcols)
    B = flint.fmpq_mat(len(piv), len(piv), [int(v) for v in ATd[np.ix_(prow, piv)].ravel()])
    rhs = []
    fpos = {c: k for k, c in enumerate(cols_T)}
    for ri in prow:
        s = CSTAR - int(val[T[ri]])
        row = AT[ri]
        for c, a in zip(row.indices, row.data):
            if c not in set(pivcols):
                s -= int(a) * hx[c]
        rhs.append(s)
    sol = B.solve(flint.fmpq_mat(len(piv), 1, [flint.fmpq(q.numerator, q.denominator) for q in rhs]))
    for k, c in enumerate(pivcols):
        q = sol[k, 0]
        hx[c] = F(int(q.p), int(q.q))
    L = 1
    for q in hx:
        L = L * q.denominator // np.gcd(L, q.denominator) if q.denominator != 1 else L
    print(f"common denominator {L} ({time.time() - t0:.0f}s)", flush=True)
    # exact check of every admissible pattern: c* - val - A h >= 0
    hi_int = [q.numerator * (L // q.denominator) for q in hx]
    Ah = [0] * N
    Acoo = A[:, 1:].tocoo()
    for i, j, a in zip(Acoo.row, Acoo.col, Acoo.data):
        Ah[i] += int(a) * hi_int[j]
    worst = max(Ah[i] + int(val[i]) * L for i in range(N))
    print(f"exact check: max (val + A h) = {F(worst, L)} vs c* = {CSTAR}: "
          f"{'OK' if F(worst, L) <= CSTAR else 'FAIL'} ({time.time() - t0:.0f}s)", flush=True)
    if F(worst, L) <= CSTAR and out:
        pickle.dump({"W": W, "cons": cons, "terms": terms, "offs": offs, "h": hx, "L": L,
                     "c": CSTAR}, open(out, "wb"))
        print("saved", out)
    return F(worst, L) <= CSTAR
