"""Window LPs restricted to the glue motifs of the family crystals.

The family crystals use a small set of glue windows (p2_glue_vocab.py, logs/p2_glue_vocab.json:
classes up to the 16 symmetries).  Restrict the 3x3 period-2 LP to the allowed windows plus the
glue windows of a motif set M and ask
  - value(0): the largest density of a pseudo-measure on these windows;
  - kappa_LP: the largest mu with density + mu * phi <= 1/2 for all such pseudo-measures.
kappa_LP > 0 would be a local proof (a window certificate) that glue made of M costs density;
value(0) > 1/2 means the relaxation builds fake solutions out of M alone.
ROWS=4: the 3x4 pair window instead, keeping the patterns whose two 3x3 sub-windows are allowed
or glue of M (phi is still the frequency of glue among the 3x3 windows).
usage: [ROWS=4] python3 p2_motif_lp.py [FAMILY ...] [-FAMILY ...]   (motifs of these families, minus
       those of the -FAMILY ones; default: all)
       (run from search/)"""
import os
import json
import sys
from fractions import Fraction as F
import numpy as np
import highspy
import scipy.sparse as sp
from p2avg_lp import setup
from certlib import admissible_patterns, keys
from p2_family_core import PAIR, CACHE
from p2_glue_vocab import canon_table


def build(W, cons, terms, keep_pats):
    pats = keep_pats
    idx = {q: i for i, q in enumerate(W)}
    N = len(pats)
    offs, nv = [], 1
    for d, pts in terms:
        offs.append(nv)
        nv += 1 << len(pts)
    r = np.arange(N)
    rows, cols, vals = [r], [np.zeros(N, dtype=np.int64)], [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]
        cols += [o + keys(pats, W, pts, d), o + keys(pats, W, pts, (0, 0, 0))]
        vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    A.sum_duplicates()
    val = (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(float) / 2
    return A, val, nv


def solve(A, rhs_val, nv):
    """min c with rhs_val + A h <= c (h in [-30, 30]); returns c."""
    N = A.shape[0]
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    L = highspy.HighsLp()
    L.num_col_, L.num_row_ = nv, N
    c = np.zeros(nv); c[0] = 1
    lo, hi = np.full(nv, -30.0), np.full(nv, 30.0)
    lo[0], hi[0] = -inf, inf
    L.col_cost_, L.col_lower_, L.col_upper_ = c, lo, hi
    L.row_lower_, L.row_upper_ = np.full(N, -inf), -rhs_val
    L.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    L.a_matrix_.start_, L.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    L.a_matrix_.value_ = A.data
    h.passModel(L)
    h.run()
    return h.getSolution().col_value[0]


def main():
    rows = int(os.environ.get('ROWS', '3'))
    W, cons, terms = setup(3, rows)
    pats = admissible_patterns(W, cons)
    ok = np.zeros(1 << 18, dtype=bool)
    ok[np.load(CACHE)] = True
    canon = canon_table()
    per = json.load(open('logs/p2_glue_vocab.json'))
    fams = [f for f in sys.argv[1:] if not f.startswith('-')] or list(per)
    fams += [f for f in sys.argv[1:] if f.startswith('-')]
    M = set()
    for f in fams:
        if f.startswith('-'):
            continue
        M |= set(per[f])
    for f in fams:                   # -FAMILY: drop that family's classes
        if f.startswith('-'):
            M -= set(per[f[1:]])
    Marr = np.array(sorted(M))
    idx = {tuple(q): k for k, q in enumerate(W)}
    centres = [0] if rows == 3 else [-1, 0]
    glue = np.zeros(len(pats), dtype=bool)
    bad = np.zeros(len(pats), dtype=bool)
    for c in centres:            # the 3x3 sub-windows, as codes in PAIR order
        sub = np.zeros(len(pats), dtype=np.int64)
        for n, (i, j, t) in enumerate(PAIR):
            sub |= ((pats >> idx[(i, j + c, t)]) & 1) << n
        gl = ~ok[sub]
        if c == 0:
            g0 = gl                  # phi: glue frequency of the 3x3 window at the origin
        glue |= gl
        bad |= gl & ~np.isin(canon[sub], Marr)
    inM = ~bad
    keep = ~glue | (glue & inM)
    P = pats[keep]
    g = g0[keep].astype(float)
    print(f"3x{rows}, motifs of {', '.join(fams)}: {len(M)} classes, {int((glue & inM).sum())} glue windows; "
          f"{len(P)} windows with the allowed ones", flush=True)
    A, val, nv = build(W, cons, terms, P)
    v0 = solve(A, val, nv)
    print(f"  value(0) = {v0:.6f} (largest density of a pseudo-measure on these windows)", flush=True)
    if v0 > 0.5 + 1e-7:
        return
    lo, hi = 0.0, 0.5
    for _ in range(30):
        mu = (lo + hi) / 2
        if solve(A, val + mu * g, nv) <= 0.5 + 1e-8:
            lo = mu
        else:
            hi = mu
    print(f"  kappa_LP = {lo:.6f} (1/{1 / lo if lo > 0 else float('inf'):.2f}): density + kappa phi <= 1/2 "
          f"on every pseudo-measure", flush=True)


if __name__ == '__main__':
    main()
