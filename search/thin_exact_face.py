"""Exactness (ROADMAP "Status and priorities", item 1): an exact rational certificate of the coupled A2
thin LP at its optimum, from a vertex.

The LP of p2_wide_thin.py (orbit rows; columns c, h_H, h_V, z) is solved by IPM with crossover, so
the solution is a vertex: it is the unique solution of its tight rows, hence rational with small
denominators when those rows have small subdeterminants (they are incidence-like: +-1 on keys,
small counts on rotation orbits).  Each variable is reconstructed by continued fractions
(denominator <= DMAX), then the certificate is verified exactly, in integers, on every word (all
words, not orbit representatives):
    val(w) - c + sR h_H(R) - sL h_H(L) + sT h_V(T) - sB h_V(B) + F_z(w) <= 0.
If the reconstruction fails (some word violated, or c not reproduced), DMAX is raised.
usage: [SECTOR=A2] [DMAX=10^7] python3 thin_exact_face.py K   (run from search/)"""
import os
import sys
import time
from fractions import Fraction
from math import lcm
import numpy as np
import highspy
from p2_wide_thin import setup, build_lp, words, canon_keys, square_orbit, square_rot_inv


def solve_vertex(lp, solver='ipm'):
    A, val, nv, N = lp['A'], lp['val'], lp['nv'], lp['N']
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", solver)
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
    return np.array(h.getSolution().col_value), h.modelStatusToString(h.getModelStatus())


def verify(Wd, k, T, lp, xq, c):
    """Exact check of the rational certificate xq (list of Fractions) at value c on every word."""
    oH, oV, orbs = lp['oH'][:, 0], lp['oV'][:, 0], lp['orbs'][:, 0]
    nH, nV = len(oH), len(oV)
    den = lcm(*[q.denominator for q in xq], c.denominator, 2 * Wd if k % 2 else 4 * Wd)
    X = np.array([int(q * den) for q in xq], dtype=object)
    if max(abs(int(v)) for v in X) < 2 ** 50:          # small enough for int64 sums
        X = X.astype(np.int64)
    hH, hV, Z = X[1:1 + nH], X[1 + nH:1 + nH + nV], X[1 + nH + nV:]
    cden = int(c * den)
    allw, N = words(T, Wd, k, reps_only=False)
    pc = np.array([bin(v).count('1') for v in range(64)])
    worst, CH = None, 1 << 21
    for a in range(0, N, CH):
        x = allw[a:a + CH]
        pcx = pc.astype(object) if X.dtype == object else pc
        if k % 2:
            v = pcx[x[:, k // 2]] * (den // (2 * Wd))
        else:
            v = (pcx[x[:, k // 2 - 1]] + pcx[x[:, k // 2]]) * (den // (4 * Wd))
        left = ((x & 3) | ((x >> 3) & 3) << 2).astype(np.int64)
        right = (((x >> 1) & 3) | ((x >> 4) & 3) << 2).astype(np.int64)
        cl, sl = canon_keys(left, 2, 0)
        cr, sr = canon_keys(right, 2, 0)
        ct, st = canon_keys(x[:, 1:].astype(np.int64), Wd, 2)
        cb, sb = canon_keys(x[:, :-1].astype(np.int64), Wd, 2)
        il, ir = np.searchsorted(oH, cl[:, 0]), np.searchsorted(oH, cr[:, 0])
        it, ib = np.searchsorted(oV, ct[:, 0]), np.searchsorted(oV, cb[:, 0])
        assert (oH[il] == cl[:, 0]).all() and (oV[it] == ct[:, 0]).all()
        if X.dtype == object:
            sr, sl, st, sb = (a.astype(object) for a in (sr, sl, st, sb))
        lhs = v - cden + sr * hH[ir] - sl * hH[il] + st * hV[it] - sb * hV[ib]
        for j in range(k - Wd + 1):
            sq = x[:, j:j + Wd].astype(np.int64)
            lhs += Z[np.searchsorted(orbs, square_orbit(sq, Wd)[:, 0])]
            lhs -= Z[np.searchsorted(orbs, square_orbit(square_rot_inv(sq, Wd), Wd)[:, 0])]
        m = int(max(lhs)) if lhs.dtype == object else int(lhs.max())
        worst = m if worst is None else max(worst, m)
    return worst, den, N


def main():
    Wd, k = 3, int(sys.argv[1])
    dmax = int(float(os.environ.get('DMAX', '1e7')))
    t0 = time.time()
    T = setup(Wd, os.environ.get('SECTOR', 'A2'))
    lp = build_lp(Wd, k, True, T)
    xs, status = solve_vertex(lp, os.environ.get('VSOLVER', 'ipm'))
    print(f"3x{k}: {lp['N']} orbit rows, {lp['nv']} variables; vertex value {xs[0]:.12f} ({status}, "
          f"{time.time() - t0:.0f}s)", flush=True)
    while True:
        xq = [Fraction(float(v)).limit_denominator(dmax) for v in xs]
        c = xq[0]
        worst, den, N = verify(Wd, k, T, lp, xq, c)
        dens = sorted({q.denominator for q in xq})
        print(f"  DMAX = {dmax:.0e}: c = {c} = {float(c):.12f}; common denominator {den}, largest denominators "
              f"{dens[-3:]}; worst row over all {N} words: {worst}/{den} ({time.time() - t0:.0f}s)", flush=True)
        if worst <= 0:
            print(f"  EXACT CERTIFICATE at c = {c}, verified on every word", flush=True)
            np.save(f'logs/impossibility/exact/exact_3x{k}.npy', np.array([str(q) for q in xq]))
            return
        if dmax >= 10 ** 12:
            print("  reconstruction failed up to DMAX = 1e12", flush=True)
            return
        dmax *= 100


if __name__ == '__main__':
    main()
