"""Glue seeds: do tiny non-genuine sub-patterns carry the whole period-2 excess?

A *seed* is a pair pattern on a small a x b rectangle (both phases; in either orientation inside the
window) that occurs in no density-1/2 orbit of period dividing 2 on a torus with at most 32 cells.
The density-1/2 orbits use only 52 of the 64 admissible 3 x 1 pair patterns and 146 of the 256 2 x 2
ones.  For each seed shape the script re-solves the period-2 average LP on the cols x rows pair window
without the patterns that contain a seed (variant "mixed": only seeds whose two phases differ in some
cell but are not complementary are removed).  A value of exactly 1/2 means that every fake solution
contains a seed, so the seeds are candidates for the dangerous configurations.
usage: python3 p2_seed_lp.py COLS ROWS SHAPES      (SHAPES like 3x1,2x2,3x2; run from search/)"""
import sys
import numpy as np
import highspy
import scipy.sparse as sp
from p2avg_lp import setup
from certlib import admissible_patterns, keys
from p2_coboundary import patterns

k, l = int(sys.argv[1]), int(sys.argv[2])
shapes = [tuple(int(v) for v in s.split('x')) for s in sys.argv[3].split(',')]
W, cons, terms = setup(k, l)
pats = admissible_patterns(W, cons)
idx = {q: i for i, q in enumerate(W)}
val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(float)
oi, oj = k // 2, l // 2


def lp(keep):
    P = pats[keep]; v = val[keep]; N = len(P)
    offs, nv = [], 1
    for d, pts in terms: offs.append(nv); nv += 1 << len(pts)
    r = np.arange(N); rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]; cols += [o + keys(P, W, pts, d), o + keys(P, W, pts, (0, 0, 0))]; vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv)); A.sum_duplicates()
    h = highspy.Highs(); h.setOptionValue("output_flag", False); h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf; L = highspy.HighsLp(); L.num_col_ = nv; L.num_row_ = N
    c = np.zeros(nv); c[0] = 1; lo = np.full(nv, -30.0); hi = np.full(nv, 30.0); lo[0] = -inf; hi[0] = inf
    L.col_cost_ = c; L.col_lower_ = lo; L.col_upper_ = hi; L.row_lower_ = np.full(N, -inf); L.row_upper_ = -v
    L.a_matrix_.format_ = highspy.MatrixFormat.kColwise; L.a_matrix_.start_ = A.indptr.astype(np.int32)
    L.a_matrix_.index_ = A.indices.astype(np.int32); L.a_matrix_.value_ = A.data
    h.passModel(L); h.run()
    return h.getSolution().col_value[0]


print(f"{k}x{l}: {len(pats)} admissible, LP {lp(np.ones(len(pats), bool)):.6f}", flush=True)
for a, b in shapes:
    G, _ = patterns(a, b, 32)
    half = a * b
    gen = np.unique((G.astype(np.int64) << np.arange(2 * half, dtype=np.int64)).sum(axis=1))
    has_seed = np.zeros(len(pats), bool)
    has_mixed_seed = np.zeros(len(pats), bool)
    # every placement of an a x b frame inside the window, read directly and transposed (b x a)
    for (fa, fb, tr) in ((a, b, False), (b, a, True)) if a != b else ((a, b, False),):
        for x0 in range(-oi, k - oi - fa + 1):
            for y0 in range(-oj, l - oj - fb + 1):
                code = np.zeros(len(pats), dtype=np.int64)
                for t in (0, 1):
                    for jj in range(b):
                        for ii in range(a):
                            # frame cell (ii, jj) of the a x b seed; transposed placements swap axes
                            q = (x0 + jj, y0 + ii, t) if tr else (x0 + ii, y0 + jj, t)
                            code |= ((pats >> idx[q]) & 1) << (t * half + jj * a + ii)
                bad = ~np.isin(code, gen)
                lo_, hi_ = code & ((1 << half) - 1), code >> half
                mixed = (lo_ != hi_) & ((lo_ ^ hi_) != (1 << half) - 1)
                has_seed |= bad
                has_mixed_seed |= bad & mixed
    for name, rm in (('all seeds', has_seed), ('mixed seeds', has_mixed_seed)):
        print(f"  {a}x{b} {name:11s}: {int(rm.sum())} patterns removed, LP {lp(~rm):.6f}", flush=True)
