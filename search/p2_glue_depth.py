"""Glue experiment G1 (ROADMAP): how deep does a glue window stay genuine?

For a glue pattern P of the 3 x l pair window (mixed, and in no density-1/2 orbit on a torus with at
most 32 cells), its *depth* is the largest h such that every horizontal slice of P made of h
consecutive rows (both phases) is genuine at height h.  Depth l - 1 means that P is two genuine
pieces of height l - 1, overlapping in l - 2 rows, that no genuine orbit joins: a seam between
genuine slabs.  A small depth means that P is non-genuine already on a few rows.  The script prints
the glue mass by depth and, for the slices of height depth + 1, where the first non-genuine slice
sits (bottom, middle or top of the window).
Fake solution: the IPM optimum of maximal support for l <= 4 (as in p2_genuine_mass.py), else the
heaviest glue patterns saved by p2_glue_gpu.py (logs/p2_glue_3{l}_top.npy).
usage: python3 p2_glue_depth.py ROWS      (run from search/)"""
import sys
import numpy as np
import highspy
from p2avg_lp import setup, solve
from certlib import admissible_patterns
from p2_coboundary import patterns

k, l = 3, int(sys.argv[1])
gen = {}
for h in range(1, l + 1):
    G, _ = patterns(k, h, 32)
    gen[h] = set((G.astype(np.int64) << np.arange(2 * k * h, dtype=np.int64)).sum(axis=1).tolist())

if l <= 4:
    W, cons, terms = setup(k, l)
    x, pats, offs, A, val = solve(W, cons, terms)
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
    mu = -np.array(h.getSolution().row_dual)
    mu[mu < 1e-9] = 0
    mu /= mu.sum()
    half = k * l
    mixed = ((pats & ((1 << half) - 1)) != (pats >> half)) & \
            (((pats & ((1 << half) - 1)) ^ (pats >> half)) != (1 << half) - 1)
    glue = (mu > 0) & mixed & ~np.isin(pats, np.array(sorted(gen[l]), dtype=np.int64))
    P, m = pats[glue], mu[glue]
    print(f"3x{l}: exact optimum, glue mass {m.sum():.4f} on {len(P)} patterns", flush=True)
else:
    top = np.load(f'logs/p2_glue_3{l}_top.npy')
    P, m = top[:, 0], top[:, 1] / 1e12
    print(f"3x{l}: {len(P)} heaviest glue patterns, mass {m.sum():.4f}", flush=True)


def slice_code(p, j0, h):
    """Code of rows j0 .. j0+h-1 of the 3 x l pattern p, in the bit order of the 3 x h window."""
    c = 0
    for t in (0, 1):
        for j in range(h):
            for i in range(k):
                c |= ((p >> (t * k * l + (j0 + j) * k + i)) & 1) << (t * k * h + j * k + i)
    return c


depth = np.zeros(len(P), dtype=int)
where = []
for n, p in enumerate(P):
    p = int(p)
    d = 0
    for h in range(1, l):
        if all(slice_code(p, j0, h) in gen[h] for j0 in range(l - h + 1)):
            d = h
        else:
            break
    depth[n] = d
    bad = [j0 for j0 in range(l - d) if slice_code(p, j0, d + 1) not in gen[d + 1]]
    where.append(bad)
tot = m.sum()
for d in range(l):
    sel = depth == d
    if sel.any():
        pos = {}
        for n in np.where(sel)[0]:
            for j0 in where[n]:
                pos[j0] = pos.get(j0, 0) + m[n] / len(where[n])
        ps = ", ".join(f"rows {j0}-{j0 + d}: {v / m[sel].sum():.0%}" for j0, v in sorted(pos.items()))
        print(f"  depth {d}: {sel.sum()} patterns, {m[sel].sum() / tot:.1%} of the glue mass; "
              f"first non-genuine slices of height {d + 1} at {ps}", flush=True)
