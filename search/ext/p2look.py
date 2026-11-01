import sys; sys.path.insert(0, '..')
import numpy as np
from incenum import enumerate_admissible
from p2avg_lp import setup
from p2big import index_terms_W
k, l = int(sys.argv[1]), int(sys.argv[2]); beta = float(sys.argv[3])
W, cons, terms = setup(k, l)
pats = enumerate_admissible(W, cons)
idx = {q: i for i, q in enumerate(W)}
val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.float64)
T = index_terms_W(pats, W, terms, val)
x = np.load(f"p2avg_{k}{l}.npy")
offs = np.cumsum([0] + [t[2] for t in T])
v = val.copy()
for kk, (i0, i1, n) in enumerate(T):
    h = x[offs[kk]:offs[kk + 1]]; v += h[i1] - h[i0]
m = v.max(); e = np.exp(beta * (v - m)); pi = e / e.sum()
print("max v", m, "E_pi val", (pi * val).sum())
# density of each phase pattern in the window
dens = np.array([bin(int(p)).count('1') for p in pats[:1]])
xs = sorted(set(q[0] for q in W)); ys = sorted(set(q[1] for q in W))
def show(p):
    out = []
    for j in ys:
        out.append(''.join('#' if (p >> idx[(i, j, 0)]) & 1 else '.' for i in xs) + '  ' +
                   ''.join('#' if (p >> idx[(i, j, 1)]) & 1 else '.' for i in xs))
    return '\n'.join(out)
o = np.argsort(-pi)
cum = 0
for r in o[:40]:
    cum += pi[r]
    print(f"pi={pi[r]:.4f} (cum {cum:.3f}) v={v[r]:.5f} val={val[r]}"); print(show(int(pats[r])))
# window density statistics under pi
pc = np.zeros(len(pats))
for q in W:
    pc += (pats >> idx[q]) & 1
print("E_pi window density", (pi * pc).sum() / len(W))
