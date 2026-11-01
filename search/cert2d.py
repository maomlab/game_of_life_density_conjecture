"""Find an exact rational telescoping certificate for d(S) <= 3 on the 3x3 window.
Window W = {-1,0,1}^2 (cells indexed (i,j)); value cell = (0,0).
Terms: d1 = (1,0), W1' = {-1,0} x {-1,0,1}; d2 = (0,1), W2' = {-1,0,1} x {-1,0}.
Constraint for every admissible P on W:
   P(0,0) + h1(P|W1'+d1) - h1(P|W1') + h2(P|W2'+d2) - h2(P|W2') <= c ."""
import itertools, json, sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
import scipy.sparse as sp

W = [(i, j) for j in (-1, 0, 1) for i in (-1, 0, 1)]   # order: row-major by j then i
idx = {q: k for k, q in enumerate(W)}
OFF = [(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1) if (a, b) != (0, 0)]
W1 = [(i, j) for j in (-1, 0, 1) for i in (-1, 0)]
W2 = [(i, j) for j in (-1, 0) for i in (-1, 0, 1)]
d1, d2 = (1, 0), (0, 1)
MAXDEG = int(sys.argv[1]) if len(sys.argv) > 1 else 3

def admissible(P):
    for q in W:
        if P[idx[q]]:
            n = sum(1 for o in OFF if (q[0]+o[0], q[1]+o[1]) in idx and P[idx[(q[0]+o[0], q[1]+o[1])]])
            if n > MAXDEG:
                return False
    return True

def sub(P, Wp, d):
    k = 0
    for b, q in enumerate(Wp):
        if P[idx[(q[0]+d[0], q[1]+d[1])]]:
            k |= 1 << b
    return k

pats = [P for P in itertools.product((0, 1), repeat=9) if admissible(P)]
print("admissible patterns", len(pats))
n1, n2 = 1 << len(W1), 1 << len(W2)
# variables: c, h1[0..n1), h2[0..n2)
nv = 1 + n1 + n2
rows, cols, vals, rhs = [], [], [], []
for r, P in enumerate(pats):
    coef = {}
    def add(v, a):
        coef[v] = coef.get(v, 0) + a
    add(0, -1)
    add(1 + sub(P, W1, d1), 1); add(1 + sub(P, W1, (0, 0)), -1)
    add(1 + n1 + sub(P, W2, d2), 1); add(1 + n1 + sub(P, W2, (0, 0)), -1)
    for v, a in coef.items():
        if a != 0:
            rows.append(r); cols.append(v); vals.append(a)
    rhs.append(-P[idx[(0, 0)]])
A = sp.csr_matrix((vals, (rows, cols)), shape=(len(pats), nv))
cost = np.zeros(nv); cost[0] = 1
# small secondary objective to keep h small: bounded box
bounds = [(None, None)] + [(-4, 4)] * (n1 + n2)
res = linprog(cost, A_ub=A, b_ub=np.array(rhs, float), bounds=bounds, method='highs')
print("LP c =", res.fun)
x = res.x
# rationalize
for den in (1, 2, 4, 6, 8, 12, 16, 24, 48, 120, 720, 5040):
    xr = [F(round(v * den), den) for v in x]
    xr[0] = F(1, 2)
    ok = True
    for P in pats:
        val = P[idx[(0, 0)]] + xr[1 + sub(P, W1, d1)] - xr[1 + sub(P, W1, (0, 0))] \
              + xr[1 + n1 + sub(P, W2, d2)] - xr[1 + n1 + sub(P, W2, (0, 0))]
        if val > xr[0]:
            ok = False; break
    print("den", den, "ok" if ok else "fail")
    if ok:
        break
