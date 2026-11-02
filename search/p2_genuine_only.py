"""Can the period-2 LP excess be assembled from genuine pieces alone?  p2_forbid.py removes the
mixed windows of known density-1/2 orbits; this script does the opposite and removes the glue.
It re-solves the period-2 average LP on a cols x rows pair window restricted to
  static        windows whose two phases are equal (still-life pieces),
  static+compl  static windows and complementary ones (second phase the negation of the first),
  +genuine      those and the mixed windows that occur in some density-1/2 orbit of period
                dividing 2 (tori with at most 32 cells and the cylinders of CYL, as in
                p2_genuine_mass.py),
  genuine       only windows that occur in such an orbit.
A value above 1/2 for +genuine means the fake solutions need no glue: genuine pieces, each of
which sits in a density-1/2 orbit, combine locally into a pseudo-measure of density above 1/2.
usage: [CYL=2,3,4,5] [EXTRA=codes.npy] python3 p2_genuine_only.py COLS ROWS      (run from search/)"""
import os
import sys
import numpy as np
import highspy
import scipy.sparse as sp
from p2avg_lp import setup
from certlib import admissible_patterns, keys
from p2_coboundary import patterns

k, l = int(sys.argv[1]), int(sys.argv[2])
W, cons, terms = setup(k, l)
nb = len(W); half = nb // 2
mask = (1 << half) - 1
G, _ = patterns(k, l, 32)
if os.environ.get('CYL'):
    from p2_critical import cyl_patterns
    G = np.unique(np.concatenate([G, cyl_patterns(k, l, [int(v) for v in os.environ['CYL'].split(',')])]), axis=0)
gcodes = np.unique((G.astype(np.int64) << np.arange(nb, dtype=np.int64)).sum(axis=1))
if os.environ.get('EXTRA'):              # more genuine codes, e.g. from p2_genuine_closure.py
    gcodes = np.union1d(gcodes, np.load(os.environ['EXTRA']))
full = nb <= 24
if full:
    pats = admissible_patterns(W, cons)
else:
    # 2^nb candidates do not fit in memory: enumerate only the static, complementary and genuine
    # windows and keep the admissible ones (the full LP is then skipped below)
    c = np.arange(1 << half, dtype=np.int64)
    cand = np.unique(np.concatenate([c | (c << half), c | ((c ^ mask) << half), gcodes]))
    ok = np.isin(cand, admissible_patterns(W, cons, P=cand))
    pats = cand[ok]
idx = {q: i for i, q in enumerate(W)}
val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(float)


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
    return h.getSolution().col_value[0], h.getModelStatus()


genuine = np.isin(pats, gcodes)
static = (pats & mask) == (pats >> half)
compl = ((pats & mask) ^ (pats >> half)) == mask
print(f"{k}x{l}: {len(pats)} admissible{'' if full else ' candidates'}, {static.sum()} static, {compl.sum()} complementary, "
      f"{genuine.sum()} genuine ({(genuine & ~static & ~compl).sum()} mixed)", flush=True)
for name, keep in ((('all', np.ones(len(pats), bool)),) if full else ()) + (('static', static), ('static+compl', static | compl),
                   ('+genuine', static | compl | genuine), ('genuine', genuine)):
    if keep.sum() > 2_000_000:                # beyond the interior-point solver (see p2_glue_gpu.py)
        continue
    value, st = lp(keep)
    print(f"  {name:13s} ({keep.sum():8d} patterns): {value:.6f}  [{st}]", flush=True)
    if os.environ.get('EXACT') and name == '+genuine' and abs(value - 0.5) < 1e-7:
        # exact rational certificate for 2 * density <= 1 on the glue-free patterns
        from fractions import Fraction
        from exact_lp import exact_cert
        ok = exact_cert(W, cons, terms, Fraction(1), pats=pats[keep], val=(2 * val[keep]).astype(np.int64),
                        out=f"logs/p2_noglue_{k}{l}_exact.pkl")
        print(f"  exact certificate of value 1/2: {ok}", flush=True)
