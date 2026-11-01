import sys; sys.path.insert(0, '..')
import numpy as np, highspy
from p2avg_lp import setup, solve
W, cons, terms = setup(3, 3)
x, pats, offs, A, val = solve(W, cons, terms)
# re-solve to get duals: rebuild via highspy directly
import scipy.sparse as sp
N, nv = A.shape
h = highspy.Highs(); h.setOptionValue("output_flag", False); h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
inf = highspy.kHighsInf
lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
cost = np.zeros(nv); cost[0] = 1
lo = np.full(nv, -30.); hi = np.full(nv, 30.); lo[0] = -inf; hi[0] = inf
lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
Ac = A.tocsc()
lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
lp.a_matrix_.start_ = Ac.indptr.astype(np.int32); lp.a_matrix_.index_ = Ac.indices.astype(np.int32); lp.a_matrix_.value_ = Ac.data
h.passModel(lp); h.run()
w = -np.array(h.getSolution().row_dual)
idx = {q: k for k, q in enumerate(W)}
def show(p):
    rows = []
    for j in (-1, 0, 1):
        r0 = ''.join('#' if (p >> idx[(i, j, 0)]) & 1 else '.' for i in (-1, 0, 1))
        r1 = ''.join('#' if (p >> idx[(i, j, 1)]) & 1 else '.' for i in (-1, 0, 1))
        rows.append(r0 + '  ' + r1)
    return '\n'.join(rows)
o = np.argsort(-w)
print("support", (w > 1e-6).sum(), "density", (w * val).sum() / w.sum())
# group by density of 3x3 phases
dens0 = np.array([bin(int(p) & 0x1ff).count('1') for p in pats])
for r in o[:60]:
    if w[r] < 1e-6: break
    print(f"w={w[r]:.4f} val={val[r]}"); print(show(int(pats[r])))
