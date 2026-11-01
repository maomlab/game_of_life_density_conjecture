"""Local translation-invariant LP relaxation for the max density of S subset Z^2 with d(S) <= maxdeg.
Window: w (x-extent) by h (y-extent). Patterns stored as arrays of shape (h, w)."""
import sys, numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

def enum_patterns(w, h, maxdeg=3):
    R = 1 << w
    def ok(a, b, c):
        for i in range(w):
            if (b >> i) & 1:
                n = -1
                for r in (a, b, c):
                    for j in (i - 1, i, i + 1):
                        if 0 <= j < w and (r >> j) & 1:
                            n += 1
                if n > maxdeg:
                    return False
        return True
    OK = np.array([[[ok(a, b, c) for c in range(R)] for b in range(R)] for a in range(R)])
    pats = []
    def rec(rows):
        if len(rows) == h:
            if OK[rows[-2] if h > 1 else 0, rows[-1], 0]:
                pats.append(tuple(rows))
            return
        for r in range(R):
            if len(rows) >= 1:
                above = rows[-2] if len(rows) >= 2 else 0
                if not OK[above, rows[-1], r]:
                    continue
            rec(rows + [r])
    rec([])
    return pats  # list of tuples of row ints

def solve(w, h, maxdeg=3, verbose=True):
    pats = enum_patterns(w, h, maxdeg)
    N = len(pats)
    rows = np.array(pats, dtype=np.int64)  # N x h
    mask_w1 = (1 << (w - 1)) - 1
    # horizontal sub-windows: columns [0, w-1) and [1, w)
    left = rows & mask_w1
    right = rows >> 1
    def key(a):
        # encode rows into single int
        k = np.zeros(a.shape[0], dtype=object)
        out = []
        for r in map(tuple, a):
            out.append(r)
        return out
    from collections import defaultdict
    idx = {}
    cons_r, cons_c, cons_v = [], [], []
    def get(k):
        if k not in idx:
            idx[k] = len(idx)
        return idx[k]
    for p in range(N):
        kL = ('H',) + tuple(left[p]); kR = ('H',) + tuple(right[p])
        if kL != kR:
            cons_r += [get(kL), get(kR)]; cons_c += [p, p]; cons_v += [1.0, -1.0]
        kB = ('V',) + tuple(rows[p][:-1]); kT = ('V',) + tuple(rows[p][1:])
        if kB != kT:
            cons_r += [get(kB), get(kT)]; cons_c += [p, p]; cons_v += [1.0, -1.0]
    M = len(idx)
    A = sp.csr_matrix((cons_v, (cons_r, cons_c)), shape=(M, N))
    # add normalization row
    A = sp.vstack([A, sp.csr_matrix(np.ones((1, N)))]).tocsr()
    b = np.zeros(M + 1); b[-1] = 1
    # objective: average density over window
    dens = np.array([sum(bin(r).count('1') for r in pt) for pt in pats], dtype=float) / (w * h)
    res = linprog(-dens, A_eq=A, b_eq=b, bounds=(0, None), method='highs')
    if verbose:
        print(f"w={w} h={h} maxdeg={maxdeg} patterns={N} constraints={M+1} LP value={-res.fun:.6f}", flush=True)
    return -res.fun, res, pats

if __name__ == "__main__":
    md = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    for (w, h) in [(3, 3), (3, 4), (4, 4), (3, 5), (4, 5), (3, 6), (3, 7)]:
        solve(w, h, md)
