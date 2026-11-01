"""3x3x2 window; admissible = (A,B) with A' 5x5 extension, B = life(A') on the inner 3x3."""
import sys, time
import numpy as np
from extlp import solve_pats
t0 = time.time()
n = 5
L = np.arange(1 << 25, dtype=np.int64)
bit = lambda I, J: ((L >> (J * n + I)) & 1).astype(np.uint8)
pats = np.zeros(1 << 25, dtype=np.int64)
for j in range(3):
    for i in range(3):
        I, J = i + 1, j + 1
        cur = bit(I, J)
        cnt = np.zeros(1 << 25, dtype=np.uint8)
        for di in (-1, 0, 1):
            for dj in (-1, 0, 1):
                if (di, dj) != (0, 0):
                    cnt += bit(I + di, J + dj)
        nxt = ((cnt == 3) | ((cur == 1) & (cnt == 2))).astype(np.int64)
        pats |= cur.astype(np.int64) << (j * 3 + i)
        pats |= nxt << (9 + j * 3 + i)
pats = np.unique(pats)
print("E1 patterns", len(pats), f"({time.time()-t0:.1f}s)", flush=True)
np.save("E1_332.npy", pats)
c, x, y, info = solve_pats(pats, 3, 3, 2)
print("RESULT E1 3x3x2 LP", c)
