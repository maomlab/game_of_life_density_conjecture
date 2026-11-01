"""Exact rational certificate with c = 16/31 for the 3x3x2 window (active-set reconstruction).
1. IPM solution x (near the analytic centre of the optimal face).
2. Tight rows T (slack < tol).  Fix c = 16/31, free variables rounded to a coarse grid,
   solve A_T[:, basis] h_B = rhs exactly (flint), and verify every row exactly."""
import sys, time, pickle
from fractions import Fraction as F
import numpy as np
import flint
from lp3dfull import solve as lpsolve

t0 = time.time()
c, x, info = lpsolve(3, 3, 2, partial=False, bound=30.0)
M = info['M'].tocsr(); val = info['val']
N, nv = M.shape
cstar = F(16, 31)
# row constraint: M x + val <= 0, with M[:,0] = -1 (the c column)
slack = -(M @ x + val)
order = np.argsort(slack)
print("slack quantiles", [float(slack[order[int(q * (N - 1))]]) for q in (0, 0.01, 0.05, 0.1, 0.5)])
tol = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-6
T = np.nonzero(slack < tol)[0]
print("tight rows", len(T), "of", N, f"({time.time()-t0:.1f}s)")
A = M[T][:, 1:].toarray().astype(np.int64)      # columns = h variables
rhs_c = cstar                                   # A h <= c - val  -> tight: A h = c - val
# basis selection: Gaussian elimination mod p on columns
p = 2 ** 31 - 1
mod = flint.nmod_mat(A.shape[0], A.shape[1], [int(v) % p for v in A.ravel()], p)
R = mod.rref()[0]
piv = []
Rl = R.tolist() if hasattr(R, 'tolist') else None
r = 0
rows = R.nrows(); cols = R.ncols()
for i in range(rows):
    for j in range(cols):
        if int(R[i, j]) != 0:
            piv.append(j); break
print("rank", len(piv), f"({time.time()-t0:.1f}s)")
piv = np.array(piv)
free = np.setdiff1d(np.arange(nv - 1), piv)
# choose independent rows: rref of transpose restricted to pivot columns
modT = flint.nmod_mat(len(piv), A.shape[0], [int(v) % p for v in A[:, piv].T.ravel()], p)
RT = modT.rref()[0]
prow = []
for i in range(RT.nrows()):
    for j in range(RT.ncols()):
        if int(RT[i, j]) != 0:
            prow.append(j); break
prow = np.array(prow)
print("independent rows", len(prow))
DEN = int(sys.argv[2]) if len(sys.argv) > 2 else 62
h = [None] * (nv - 1)
for j in free:
    h[j] = F(round(x[1 + j] * DEN), DEN)
# solve for pivot columns: A[prow, piv] h_piv = (c - val[T[prow]]) - A[prow, free] h_free
B = A[np.ix_(prow, piv)]
Af = A[np.ix_(prow, free)]
hf = [h[j] for j in free]
rhs = []
for k, ri in enumerate(prow):
    s = cstar - int(val[T[ri]])
    row = Af[k]
    nz = np.nonzero(row)[0]
    s -= sum(int(row[t]) * hf[t] for t in nz)
    rhs.append(s)
Bq = flint.fmpq_mat(len(prow), len(piv), [int(v) for v in B.ravel()])
bq = flint.fmpq_mat(len(prow), 1, [flint.fmpq(s.numerator, s.denominator) for s in rhs])
sol = Bq.solve(bq)
for k, j in enumerate(piv):
    q = sol[k, 0]
    h[j] = F(int(q.p), int(q.q))
print("solved", f"({time.time()-t0:.1f}s)")
dens = set(v.denominator for v in h)
L = 1
import math
for d in dens:
    L = L * d // math.gcd(L, d)
print("lcm of denominators", L, "max |h|", float(max(abs(v) for v in h)))
# exact verification of every row: sum_j M[r, j+1] h_j + val[r] <= c
hint = [int(v * L) for v in h]
Mh = M[:, 1:]
tot = np.zeros(N, dtype=object)
Mc = Mh.tocsr()
worst = None
for r_ in range(N):
    s, e = Mc.indptr[r_], Mc.indptr[r_ + 1]
    v = sum(int(Mc.data[t]) * hint[Mc.indices[t]] for t in range(s, e)) + int(val[r_]) * L
    if worst is None or v > worst:
        worst = v
print("max row value", F(worst, L), "<= 16/31 ?", F(worst, L) <= cstar, f"({time.time()-t0:.1f}s)")
pickle.dump(dict(h=h, L=L, info_keys=[(d[1], d[4]) for d in info['dirs']], offs=info['offs']), open("exact332.pkl", "wb"))
