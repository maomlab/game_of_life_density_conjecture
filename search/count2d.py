"""Count k x l patterns in which every live cell has <= 3 live neighbours (within window)."""
import sys, itertools
import numpy as np

def rows_ok(above, cur, below, w, maxdeg=3):
    # check every live cell in `cur` has <= maxdeg live neighbours among above/cur/below
    for i in range(w):
        if (cur >> i) & 1:
            n = 0
            for r in (above, cur, below):
                for di in (-1, 0, 1):
                    j = i + di
                    if 0 <= j < w and (r >> j) & 1:
                        n += 1
            n -= 1  # itself
            if n > maxdeg:
                return False
    return True

def count(w, h, maxdeg=3):
    R = 1 << w
    ok = np.zeros((R, R, R), dtype=bool)
    for a in range(R):
        for b in range(R):
            for c in range(R):
                ok[a, b, c] = rows_ok(a, b, c, w, maxdeg)
    # dp over (prev, cur) with prev row constraint pending for cur
    # state: (r_{i-1}, r_i) where r_{i-1} already checked except needs r_i? we check row i-1 when r_i known
    dp = {}
    for b in range(R):
        for c in range(R):
            if ok[0, b, c]:
                dp[(b, c)] = dp.get((b, c), 0) + 1  # first row b checked with above=0
    for _ in range(h - 2):
        nd = {}
        for (b, c), v in dp.items():
            for d in range(R):
                if ok[b, c, d]:
                    nd[(c, d)] = nd.get((c, d), 0) + v
        dp = nd
    tot = 0
    for (b, c), v in dp.items():
        if ok[b, c, 0]:
            tot += v
    return tot

if __name__ == "__main__":
    for k in range(3, 8):
        print(k, count(k, k), 2 ** (k * k))
