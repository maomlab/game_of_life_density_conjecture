"""Rounded certificate for a window whose LP value is not a simple rational (roadmap C2).
The interior-point solution x is rounded to the grid 1/DEN; the largest left-hand side of the
certificate inequality over all admissible patterns is computed exactly in integers, and c is that
maximum rounded up to 1/CDEN.  Output: a pickle in the format of exact_lp.py for p2exact_cert.py.
usage: SHAPE="lower 4x4 / upper 3x3" python3 st_round.py DEN CDEN out.pkl"""
import os
import sys
import time
import pickle
from fractions import Fraction as F
import numpy as np
import scipy.sparse as sp
from certlib import admissible_patterns, keys
from st_shapes import window, SHAPES

shape = os.environ.get("SHAPE", "lower 4x4 / upper 3x3")
DEN, CDEN, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
t0 = time.time()
W, cons, terms = window(*SHAPES[shape])
pats = admissible_patterns(W, cons)
idx = {q: k for k, q in enumerate(W)}
N = len(pats)
offs, nv = [], 1
for d, pts in terms:
    offs.append(nv)
    nv += 1 << len(pts)
r = np.arange(N)
rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
k1s, k0s = [], []
for (d, pts), o in zip(terms, offs):
    k1, k0 = keys(pats, W, pts, d), keys(pats, W, pts, (0, 0, 0))
    k1s.append(o + k1); k0s.append(o + k0)
    rows += [r, r]; cols += [o + k1, o + k0]; vals += [np.ones(N), -np.ones(N)]
A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                  shape=(N, nv))
A.sum_duplicates(); A.eliminate_zeros()
val = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
print(f"{shape}: |W|={len(W)} patterns={N} vars={nv} ({time.time() - t0:.0f}s)", flush=True)
xfile = out.replace(".pkl", "_x.npy")
if os.path.exists(xfile):
    x = np.load(xfile)
else:
    import highspy
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -20.0); hi = np.full(nv, 20.0); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val.astype(float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    x = np.array(h.getSolution().col_value)
    np.save(xfile, x)
print(f"IPM c = {x[0]:.12f} ({time.time() - t0:.0f}s)", flush=True)
hint = np.round(x * DEN).astype(np.int64)
hint[0] = 0
lhs = val * DEN
for k1, k0 in zip(k1s, k0s):
    lhs = lhs + hint[k1] - hint[k0]
mx = int(lhs.max())
c = F(-(-mx * CDEN // DEN), CDEN)            # ceil(mx / DEN) on the grid 1/CDEN
assert c * DEN >= mx
print(f"max lhs = {mx}/{DEN} = {mx / DEN:.9f}; certified c = {c} = {float(c):.6f} "
      f"({time.time() - t0:.0f}s)", flush=True)
hx = [F(int(v), DEN) for v in hint[1:]]
pickle.dump({"W": W, "cons": cons, "terms": terms, "offs": offs, "h": hx, "L": DEN, "c": c},
            open(out, "wb"))
print("saved", out)
