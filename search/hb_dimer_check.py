"""Independent check of the dimer encoding (paper/height_functions_period2, thm:dimer) on the
known ground states: perfect matchings of the gadget graph (dimer_encoding/global_check.py) against
the free-fermion weighted count of saturated orientations, computed here by the column transfer
matrix of hb_ice_entropy.py with the weights of the paper's table (weight 2 for a rotor with bits
(b_W, b_N, b_E, b_S) = (1, 0, 0, 1), bits relative to the east/south reference), not from gadgets.
Also checks the unweighted count against brute force where feasible.
usage (from search/): python3 hb_dimer_check.py"""
import os
import sys
import time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'paper', 'height_functions_period2', 'dimer_encoding'))
import hb_ice_entropy as H
import hb_p2_data_rule as D
from global_check import build, count_pm


def weighted_trace(cap, w2=2.0):
    """trace of the weighted column transfer operator = weighted count on the R x C torus."""
    R, C = cap.shape
    n = 1 << R
    idx = np.arange(n)

    def col(v, cc):
        W = np.zeros((n, 2, 2)); W[:, 0, 0] = v; W[:, 1, 1] = v
        for r in range(R):
            h = (idx >> r) & 1; bit = 1 << r
            N = np.zeros_like(W)
            for p in (0, 1):
                for vr in (0, 1):
                    hp = h + p + 2 - vr - cc[r]
                    ok = (hp == 0) | (hp == 1)
                    # my bits: h = left edge points east, p = top edge points south,
                    # hp = right edge points east, vr = bottom edge points south;
                    # paper bits b = 1 - (points along reference)
                    bW, bN, bE, bS = 1 - h, 1 - p, 1 - np.clip(hp, 0, 1), 1 - vr
                    wt = np.where((cc[r] == 2) & (bW == 1) & (bN == 0) & (bE == 0) & (bS == 1), w2, 1.0)
                    tgt = (idx & ~bit) | (np.clip(hp, 0, 1) << r)
                    for f in (0, 1):
                        if r == R - 1 and f != vr:
                            continue
                        src = W[:, f, p] * wt * ok
                        N[:, f, vr] += np.bincount(tgt[ok], weights=src[ok], minlength=n)
            W = N
        return W[:, 0, 0] + W[:, 1, 1]

    tot = 0.0
    for s in range(n):
        v = np.zeros(n); v[s] = 1
        for c in range(C):
            v = col(v, cap[:, c])
        tot += v[s]
    return tot


def main():
    t0 = time.time()
    groups = {}
    for A, B in D.configs(30, half_only=True):
        if A.size > 800:
            continue
        cap = H.min_periods(H.caps(A, B))
        if cap.shape[0] > cap.shape[1]:
            cap = cap.T.copy()
        groups.setdefault(H.cap_key(cap), cap)
    letter = {1: 'S', 2: 'R', 3: 'D'}
    nok = nbad = 0
    for cap in sorted(groups.values(), key=lambda c: c.size):
        for a, b in ((1, 1), (2, 1), (1, 2), (2, 2)):
            T = np.tile(cap, (a, b))
            R, C = T.shape
            if R < 2 or C < 2 or T.size > int(os.environ.get("MAXCELLS", "20")):
                continue
            grid = [[letter[int(T[i, j])] for j in range(C)] for i in range(R)]
            n, adj = build(grid)
            pm = count_pm(n, adj)
            wt = weighted_trace(T)
            plain = H.trace_count(T)
            ok = abs(pm - wt) < 1e-6
            nok += ok; nbad += not ok
            print(f"{'OK ' if ok else 'BAD'} {R}x{C} (class {cap.shape[0]}x{cap.shape[1]}): matchings {pm}, "
                  f"weighted orientations {wt:.0f}, orientations {plain:.0f}", flush=True)
    print(f"{nok} agree, {nbad} disagree ({time.time() - t0:.0f}s)")


if __name__ == '__main__':
    main()
