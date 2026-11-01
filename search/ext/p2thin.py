"""Thin period-2 windows (3 columns x l rows) with coarse horizontal transfers, on the GPU.

The horizontal transfer of the 3 x l pair-window LP is a table on the two-column strip (4 bits per
row: two cells in two phases).  Here it sees the exact rows only in a band `lo..hi` (row indices
0..l-1 from the bottom) and, on every other row, a feature with few values.  The same feature map
is used on the left and on the right strip, so the transfers still telescope and the LP is still
a valid relaxation (an upper bound).  Comparing with the full table measures how much exact
information from distant rows the certificate needs, i.e. whether an automaton with few states
could replace a tall window.
usage: python3 p2thin.py l lo hi FEATURE      (FEATURE: full, none, rotor, live0, stator, any)"""
import sys
import time
sys.path.insert(0, '..')
import numpy as np
from incenum import enumerate_admissible
from p2avg_lp import setup
from certlib import keys
from smooth_gpu import SmoothGPU

# a two-column row a: bit 0 = left cell phase 0, bit 1 = right cell phase 0, bits 2, 3 = phase 1
FEAT = {
    'full': (lambda a: a, 16),
    'none': (lambda a: np.zeros_like(a), 1),
    'rotor': (lambda a: (a & 3) ^ ((a >> 2) & 3), 4),          # which of the two cells change state
    'live0': (lambda a: a & 3, 4),                             # phase-0 cells
    'stator': (lambda a: (a & 3) & ((a >> 2) & 3), 4),         # cells live in both phases
    'any': (lambda a: (a != 0).astype(np.int64), 2),           # anything live in the pair
    'type': (lambda a: ((a & 1) | ((a >> 1) & 2)) * 4 + (((a >> 1) & 1) | ((a >> 2) & 2)), 16),
}


def two_col_rows(pats, k, l, side):
    """(N, l) array of 4-bit two-column rows (columns side, side+1)."""
    out = np.zeros((len(pats), l), dtype=np.int64)
    for j in range(l):
        v = np.zeros(len(pats), dtype=np.int64)
        for t in (0, 1):
            for c in (0, 1):
                m = t * (k * l) + j * k + side + c
                v |= ((pats >> m) & 1).astype(np.int64) << (c + 2 * t)
        out[:, j] = v
    return out


def coarse_key(R, lo, hi, feat):
    f, F = FEAT[feat]
    key = np.zeros(len(R), dtype=np.int64)
    for j in range(R.shape[1]):
        if lo <= j <= hi:
            key = key * 16 + R[:, j]
        else:
            key = key * F + f(R[:, j])
    return key


if __name__ == '__main__':
    l, lo, hi, feat = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    k = 3
    t0 = time.time()
    W, cons, terms = setup(k, l)
    pats = enumerate_admissible(W, cons)
    idx = {q: i for i, q in enumerate(W)}
    val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.float64)
    N = len(pats)
    T = []
    # horizontal: coarse key of the left strip (cols 0, 1) minus that of the right strip (cols 1, 2)
    kL = coarse_key(two_col_rows(pats, k, l, 0), lo, hi, feat)
    kR = coarse_key(two_col_rows(pats, k, l, 1), lo, hi, feat)
    u, inv = np.unique(np.concatenate([kL, kR]), return_inverse=True)
    T.append((inv[:N].astype(np.int32), inv[N:].astype(np.int32), len(u)))
    # vertical: full table on the lower l-1 rows (as in p2avg_lp)
    d, pts = terms[1]
    k1 = keys(pats, W, pts, d); k0 = keys(pats, W, pts, (0, 0, 0))
    u2, inv2 = np.unique(np.concatenate([k0, k1]), return_inverse=True)
    T.append((inv2[:N].astype(np.int32), inv2[N:].astype(np.int32), len(u2)))
    print(f"3x{l} rows {lo}..{hi} exact, feature {feat}: {N} patterns, horizontal entries {len(u)}, "
          f"vertical {len(u2)} ({time.time() - t0:.0f}s)", flush=True)
    del pats
    S = SmoothGPU(val, T)
    ub, x = S.solve()
    print(f"RESULT p2thin 3x{l} rows {lo}..{hi} {feat}: upper bound {ub:.6f}", flush=True)
