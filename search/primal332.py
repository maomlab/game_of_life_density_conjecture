"""Inspect the primal (measure) side of the 3x3x2 LP: which window patterns carry weight."""
import numpy as np, highspy
from fractions import Fraction as F
from lp3dfull import build
a, b, T = 3, 3, 2
pats, val, dirs, offs, nv, M, origin = build(a, b, T, partial=False)
N = len(pats)
h = highspy.Highs(); h.setOptionValue("output_flag", False)
h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
inf = highspy.kHighsInf
lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
cost = np.zeros(nv); cost[0] = 1
lo = np.full(nv, -30.0); hi = np.full(nv, 30.0); lo[0] = -inf; hi[0] = inf
lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
Mc = M.tocsc()
lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
lp.a_matrix_.start_ = Mc.indptr.astype(np.int32); lp.a_matrix_.index_ = Mc.indices.astype(np.int32); lp.a_matrix_.value_ = Mc.data
h.passModel(lp); h.run()
sol = h.getSolution()
mu = -np.array(sol.row_dual)
print("c", sol.col_value[0], "sum mu", mu.sum(), "support", (mu > 1e-9).sum())
order = np.argsort(-mu)
def show(p):
    rows = []
    for s in range(T):
        for j in range(b):
            rows.append(''.join('#' if (p >> (s * 9 + j * 3 + i)) & 1 else '.' for i in range(a)))
    return rows
for r in order[:40]:
    if mu[r] < 1e-9: break
    p = int(pats[r]); rs = show(p)
    print(f"{mu[r]:.5f} {F(mu[r]).limit_denominator(2000)}  L0: {' '.join(rs[:3])}   L1: {' '.join(rs[3:])}")
