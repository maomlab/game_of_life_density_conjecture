import numpy as np
from extlp import solve_pats
pats = np.load("E1_332.npy")
c, x, y, info = solve_pats(pats, 3, 3, 2, crossover=False, solver="ipm")
w = -y
print("sum w", w.sum(), "density", (w * info['val']).sum())
idx = np.argsort(-w)
def show(p):
    rows = []
    for j in range(3):
        r0 = ''.join('#' if (p >> (j*3+i)) & 1 else '.' for i in range(3))
        r1 = ''.join('#' if (p >> (9+j*3+i)) & 1 else '.' for i in range(3))
        rows.append(r0 + '  ' + r1)
    return '\n'.join(rows)
k = 0
for r in idx:
    if w[r] < 1e-6: break
    k += 1
print("support size", k)
for r in idx[:40]:
    print(f"w={w[r]:.5f}  origin={int(info['val'][r])}")
    print(show(int(pats[r])))
