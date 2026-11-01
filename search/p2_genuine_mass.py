"""How much of an optimal period-2 pseudo-measure lives on genuine extremal patterns?

Solves the period-2 average LP on a cols x rows pair window (p2avg_lp.py, HiGHS IPM),
takes the optimal pseudo-measure mu (row duals), and splits its mass into patterns that occur in
some density-1/2 orbit of period dividing 2 (tori with at most 32 cells and the cylinders of
CYL, as in p2_coboundary.py) and patterns that occur in none.  It also reports the average of
(P0(o) + P1(o))/2 on each part: the excess of the LP over 1/2 must be carried by the second part.

usage: [CYL=2,3,4,5] python3 p2_genuine_mass.py COLS ROWS      (run from search/)"""
import os
import sys
import numpy as np
import highspy
from p2avg_lp import setup, solve
from certlib import admissible_patterns
from p2_coboundary import patterns

cols, rows = int(sys.argv[1]), int(sys.argv[2])
W, cons, terms = setup(cols, rows)
pats = admissible_patterns(W, cons)
# IPM without crossover: the row duals are an optimal pseudo-measure of maximal support
x, pats2, offs, A, val = solve(W, cons, terms)
assert np.array_equal(pats, pats2)
h = highspy.Highs(); h.setOptionValue("output_flag", False)
h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
inf = highspy.kHighsInf
lp = highspy.HighsLp(); lp.num_col_ = A.shape[1]; lp.num_row_ = A.shape[0]
cost = np.zeros(A.shape[1]); cost[0] = 1
lo = np.full(A.shape[1], -30.0); hi = np.full(A.shape[1], 30.0); lo[0] = -inf; hi[0] = inf
lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
lp.row_lower_ = np.full(A.shape[0], -inf); lp.row_upper_ = -val
lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
lp.a_matrix_.value_ = A.data
h.passModel(lp); h.run()
c = h.getSolution().col_value[0]
mu = -np.array(h.getSolution().row_dual)
mu[mu < 1e-9] = 0
mu /= mu.sum()
# genuine patterns, in the same bit order (layer, row, column) as p2avg_lp's window list
G, _ = patterns(cols, rows, 32)
if os.environ.get('CYL'):
    from p2_critical import cyl_patterns
    G = np.unique(np.concatenate([G, cyl_patterns(cols, rows, [int(v) for v in os.environ['CYL'].split(',')])]), axis=0)
gk = {r.tobytes() for r in np.packbits(G, axis=1, bitorder='little')}
nb = len(W)
bits = ((pats[:, None] >> np.arange(nb)[None, :]) & 1).astype(np.uint8)
pk = np.packbits(bits, axis=1, bitorder='little')
genuine = np.array([pk[i].tobytes() in gk for i in range(len(pats))])
sup = mu > 0
mg, mf = mu[genuine].sum(), mu[~genuine].sum()
dg = (mu[genuine] * val[genuine]).sum() / max(mg, 1e-300)
df = (mu[~genuine] * val[~genuine]).sum() / max(mf, 1e-300)
print(f"{cols}x{rows}: LP {c:.6f}; support {sup.sum()} patterns, {(sup & genuine).sum()} genuine; "
      f"mass on genuine {mg:.4f} (density {dg:.4f}), on the rest {mf:.4f} (density {df:.4f}); "
      f"{len(G)} genuine patterns known, {genuine.sum()} of {len(pats)} admissible are genuine", flush=True)
# what the pieces are: static windows (both phases equal), complementary ones (second phase the
# negation of the first) and mixed ones, with mass and density on each side
half = nb // 2
static = (bits[:, :half] == bits[:, half:]).all(axis=1)
compl = (bits[:, :half] != bits[:, half:]).all(axis=1)
for name, part in (('genuine', genuine), ('glue', ~genuine)):
    row = []
    for tname, tm in (('static', static), ('complementary', compl), ('mixed', ~static & ~compl)):
        m = part & tm
        ms = mu[m].sum()
        row.append(f"{tname} {ms:.4f}" + (f" (density {(mu[m] * val[m]).sum() / ms:.4f})" if ms > 0 else ""))
    print(f"  {name}: " + ", ".join(row), flush=True)
# the glue: Hamming distance to the nearest genuine pattern, and the rotor/stator/dead fractions
# (averaged over the window cells) of the glue and of the genuine part of the support
glue = np.where(sup & ~genuine)[0]
gen_sup = np.where(sup & genuine)[0]
if len(glue):
    dmin = np.array([int((bits[i][None, :] != G).sum(axis=1).min()) for i in glue])
    print(f"  glue: {len(glue)} patterns; distance to the nearest genuine pattern: "
          + ", ".join(f"{k}: {c}" for k, c in enumerate(np.bincount(dmin)) if c), flush=True)
    for name, idx in (('genuine support', gen_sup), ('glue', glue)):
        a_, b_ = bits[idx, :half].astype(float), bits[idx, half:].astype(float)
        w_ = mu[idx][:, None] / mu[idx].sum() / half
        print(f"  {name}: stator {(w_ * a_ * b_).sum():.3f}, rotor {(w_ * np.abs(a_ - b_)).sum():.3f}, "
              f"dead {(w_ * (1 - a_) * (1 - b_)).sum():.3f}", flush=True)
