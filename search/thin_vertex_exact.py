"""Exactness: the exact rational vertex of the coupled thin LP from its optimal basis.

The LP of p2_wide_thin.py is solved by IPM with crossover; the optimal basis gives a square integer
system B x_B = b on the tight rows (all columns are free: nonbasic columns sit at 0).  It is solved
exactly by mixed-precision iterative refinement: x is kept as integers over 2^E, the residual
b 2^E - B X is computed exactly (Python integers), a float LU of B solves for the correction, and
each round gains ~40 bits; after enough rounds every component is rebuilt by continued fractions
(denominator bound well below the precision) and B x = b is checked exactly.  The certificate is
then verified on every word by thin_exact_face.verify (exact integers).
usage: [CLASSES=..] [EXTRA=..] [ROUNDS=12] python3 thin_vertex_exact.py K   (run from search/)"""
import os
import sys
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import highspy
from p2_wide_thin import setup, build_lp
from thin_exact_face import verify


def solve_basis(lp):
    A, val, nv, N = lp['A'], lp['val'], lp['nv'], lp['N']
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "on")
    inf = highspy.kHighsInf
    L = highspy.HighsLp()
    L.num_col_, L.num_row_ = nv, N
    c = np.zeros(nv); c[0] = 1
    L.col_cost_, L.col_lower_, L.col_upper_ = c, np.full(nv, -inf), np.full(nv, inf)
    L.row_lower_, L.row_upper_ = np.full(N, -inf), -val
    L.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    L.a_matrix_.start_, L.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    L.a_matrix_.value_ = A.data
    h.passModel(L)
    h.run()
    b = h.getBasis()
    cs = np.array([int(s) for s in b.col_status]); rs = np.array([int(s) for s in b.row_status])
    return np.array(h.getSolution().col_value), cs, rs


def int_matvec(Bcsr, X):
    """Exact product of an integer sparse matrix with an object vector of Python ints."""
    out = np.zeros(Bcsr.shape[0], dtype=object)
    coo = Bcsr.tocoo()
    for v in np.unique(coo.data):
        m = coo.data == v
        contrib = X[coo.col[m]] * int(v)
        np.add.at(out, coo.row[m], contrib)
    return out


def main():
    Wd, k = 3, int(sys.argv[1])
    rounds = int(os.environ.get('ROUNDS', '12'))
    t0 = time.time()
    T = setup(Wd, 'A2')
    lp = build_lp(Wd, k, True, T)
    A, val = lp['A'], lp['val']
    xs, cs, rs = solve_basis(lp)
    BASIC = int(highspy.HighsBasisStatus.kBasic)
    bcols = np.flatnonzero(cs == BASIC)
    trows = np.flatnonzero(rs != BASIC)                  # nonbasic rows: tight
    print(f"3x{k}: {lp['N']} orbit rows, {lp['nv']} variables; vertex value {xs[0]:.12f}; basic columns {len(bcols)}, "
          f"tight rows {len(trows)} ({time.time() - t0:.0f}s)", flush=True)
    assert len(bcols) == len(trows), "basis not square"
    Arows = A.tocsr()[trows]
    B = Arows[:, bcols].tocsc()
    assert np.all(B.data == np.round(B.data))
    B = sp.csc_matrix((B.data.astype(np.int64), B.indices, B.indptr), shape=B.shape)
    # right-hand side: 12 * (-val) is an integer (val is a multiple of 1/12 for W = 3)
    den_b = 12
    bint = np.array([int(round(-v * den_b)) for v in val[trows]], dtype=object)
    lu = spla.splu(B.astype(float).tocsc())
    E = 0
    X = np.zeros(len(bcols), dtype=object)               # x = X / (den_b * 2^E)
    Bcsr = B.tocsr()
    for r in range(rounds):
        res = bint * (1 << E) - int_matvec(Bcsr, X)      # exact residual, scaled by den_b 2^E
        rmax = max(abs(int(v)) for v in res)
        if rmax == 0:
            break
        scale = max(rmax.bit_length() - 50, 0)
        rf = np.array([float(int(v) >> scale) if scale else float(v) for v in res])
        d = lu.solve(rf)
        # x_new = x + d * 2^scale / (den_b 2^E): keep 40 extra bits
        E2 = E + 40
        X = X * (1 << 40) + np.array([int(round(v * (1 << 40))) for v in d], dtype=object) * (1 << scale)
        E = E2
        print(f"  round {r}: residual 2^{rmax.bit_length()} at scale 2^{E}", flush=True)
    # rational reconstruction with denominator bound 2^(E/2 - 10)
    bound = 1 << max(E // 2 - 10, 20)
    xq = [Fraction(int(v), den_b << E).limit_denominator(bound) for v in X]
    Xq = np.array(xq, dtype=object)
    ok = all(sum((Fraction(int(a)) * Xq[j] for a, j in zip(Bcsr.data[Bcsr.indptr[i]:Bcsr.indptr[i + 1]],
                                                            Bcsr.indices[Bcsr.indptr[i]:Bcsr.indptr[i + 1]])), Fraction(0))
             == Fraction(int(bint[i]), den_b) for i in range(len(trows)))
    dens = sorted({q.denominator for q in xq})
    print(f"  reconstruction: B x = b exactly: {ok}; largest denominators {dens[-3:]} ({time.time() - t0:.0f}s)", flush=True)
    full = [Fraction(0)] * lp['nv']
    for j, q in zip(bcols, xq):
        full[j] = q
    c = full[0]
    worst, den, N = verify(Wd, k, T, lp, full, c)
    print(f"  c = {c} = {float(c):.12f}; worst row over all {N} words: {'0' if worst == 0 else ('> 0' if worst > 0 else '< 0')} "
          f"(common denominator has {len(str(den))} digits) ({time.time() - t0:.0f}s)", flush=True)
    if worst <= 0:
        tag = os.environ.get('TAG', f'3x{k}')
        np.save(f'logs/impossibility/exact/vertex_exact_{tag}.npy', np.array([str(q) for q in full]))
        print(f"  EXACT CERTIFICATE at c = {c}, verified on every word", flush=True)


if __name__ == '__main__':
    main()
