"""Glue experiment G5 (ROADMAP), relaxation side: the largest density of a period-2 pseudo-measure on
the cols x rows pair window as a function of its glue frequency phi (glue: windows outside the
allowed set of p2_genuine_only.py, i.e. mixed and in no density-1/2 orbit on a torus with at most 32
cells).  The LP is solved with objective density - lam * [glue] for a range of lam (Lagrangian); the
optimum of maximal support (IPM row duals) gives a point (phi, density) on the upper concave
envelope.  lam = 0 is the plain LP; large positive lam forbids glue (value 1/2); large negative lam
asks for glue only.
usage: [TABLES=1 [EXTRA_ALLOWED=file.npy]] python3 p2_glue_tradeoff.py COLS ROWS [thresh]
       (run from search/; thresh: lam* by Newton; TABLES=1: glue outside the closed allowed set / A1)"""
import sys
from fractions import Fraction
import numpy as np
import highspy
import scipy.sparse as sp
from p2avg_lp import setup
from certlib import admissible_patterns, keys
from p2_coboundary import patterns

k, l = int(sys.argv[1]), int(sys.argv[2])
W, cons, terms = setup(k, l)
pats = admissible_patterns(W, cons)
idx = {q: i for i, q in enumerate(W)}
dens = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(float)
half = k * l
mask = (1 << half) - 1
import os
if os.environ.get('TABLES') and (k, l) == (3, 3):   # glue = outside the allowed set of p2_family_core.tables()
    from p2_family_core import tables                # (the closed 1191 set; with EXTRA_ALLOWED, A1)
    glue = ~tables()[1][pats]
else:
    G, _ = patterns(k, l, 32)
    gen = np.unique((G.astype(np.int64) << np.arange(2 * half, dtype=np.int64)).sum(axis=1))
    lo, hi = pats & mask, pats >> half
    glue = ~((lo == hi) | ((lo ^ hi) == mask) | np.isin(pats, gen))
N = len(pats)
offs, nv = [], 1
for d, pts in terms: offs.append(nv); nv += 1 << len(pts)
r = np.arange(N); rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
for (d, pts), o in zip(terms, offs):
    rows += [r, r]; cols += [o + keys(pats, W, pts, d), o + keys(pats, W, pts, (0, 0, 0))]; vals += [np.ones(N), -np.ones(N)]
A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv)); A.sum_duplicates()


def solve(v):
    h = highspy.Highs(); h.setOptionValue("output_flag", False); h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf; L = highspy.HighsLp(); L.num_col_ = nv; L.num_row_ = N
    c = np.zeros(nv); c[0] = 1; lo_ = np.full(nv, -30.0); hi_ = np.full(nv, 30.0); lo_[0] = -inf; hi_[0] = inf
    L.col_cost_ = c; L.col_lower_ = lo_; L.col_upper_ = hi_; L.row_lower_ = np.full(N, -inf); L.row_upper_ = -v
    L.a_matrix_.format_ = highspy.MatrixFormat.kColwise; L.a_matrix_.start_ = A.indptr.astype(np.int32)
    L.a_matrix_.index_ = A.indices.astype(np.int32); L.a_matrix_.value_ = A.data
    h.passModel(L); h.run()
    mu = -np.array(h.getSolution().row_dual)
    mu[mu < 1e-10] = 0
    return h.getSolution().col_value[0], mu / mu.sum()


print(f"{k}x{l}: {N} admissible, {int(glue.sum())} glue", flush=True)
if len(sys.argv) > 3 and sys.argv[3] == "thresh":
    # lam* = smallest lam with LP value 1/2 (no glue): density <= 1/2 + lam* phi on this window.
    # f(lam) = max (density - lam glue) is convex and piecewise linear, so Newton from lam = 0 (each
    # optimum mu gives the subgradient -glue(mu)) increases to lam* and stops after finitely many solves
    lam = 0.0
    while True:
        c, mu = solve(dens - lam * glue)
        d, phi = np.dot(mu, dens), mu[glue].sum()
        print(f"  lam {lam:.6f}: value {c:.9f}, glue frequency {phi:.4f}, density {d:.6f}", flush=True)
        if c <= 0.5 + 1e-7 or phi < 1e-9:
            break
        lam += (c - 0.5) / phi
    print(f"  threshold lam* = {lam:.6f} ~ {Fraction(lam).limit_denominator(1000)}", flush=True)
    sys.exit()
for lam in (2.0, 0.5, 0.2, 0.1, 0.05, 0.02, 0.01, 0.0, -0.01, -0.02, -0.05, -0.1, -0.2, -0.5, -2.0):
    c, mu = solve(dens - lam * glue)
    print(f"  lam {lam:+.2f}: glue frequency {mu[glue].sum():.4f}, density {np.dot(mu, dens):.6f}", flush=True)
