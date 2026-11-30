"""Bounded repair with capacities (paper/height_functions_period2, conjecture "bounded repair" with
g = 0; experiment E4; 2026-11-29).

Layer one phi1 is the proved still-life edge-flow rule applied to the stator set (values -1, 0, 1;
div phi1 >= q away from rotors, q = +2 / 0 / -2 at stators / rotors / dead cells).  Shortfall
d+(x) = max(0, q - div phi1), surplus d-(x) = max(0, div phi1 - q).  The repair adds unit flows
along lattice paths of length <= K, d+(x) of them starting at x and at most d-(x) ending at x, and
the result must take values in {-1, 0, 1} on every edge (paths may cancel each other).  Earlier
second-layer tests (layer2_sat.py) checked only the capacity-free Hall condition, which is
necessary; this is the exact problem with capacities, solved as a time-layered integer program on
the known density-1/2 configurations.  Reports the least K for each configuration.
usage (from search/): python3 hb_repair.py [MAXCELLS [KMAX]]"""
import os
import sys
import time
from collections import Counter
import numpy as np
import scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds

import hb_p2_data_rule as D

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from gol_density import hall as _hall   # noqa: E402

_f, _den = _hall.half_boundary_still_rule()
STILL = np.zeros(1 << 12, dtype=np.int64)
for _k, _v in _f.items():
    STILL[_k] = _v // 2


def layer_one(S):
    """phi1 on horizontal edges (r, c) -> (r, c+1) and vertical edges (r, c) -> (r+1, c)."""
    R, C = S.shape
    H = np.zeros((R, C), dtype=np.int64); V = np.zeros((R, C), dtype=np.int64)
    k = 0
    codeH = np.zeros((R, C), dtype=np.int64); codeV = np.zeros((R, C), dtype=np.int64)
    for dr in (-1, 0, 1):
        for dc in (-1, 0, 1, 2):
            codeH |= np.roll(S, (-dr, -dc), (0, 1)) << k           # cell (r + dr, c + dc)
            codeV |= np.roll(S, (-dc, -dr), (0, 1)) << k           # cell (r + dc, c + dr)
            k += 1
    return STILL[codeH], STILL[codeV]


def charges(A, B):
    S = (A & B).astype(np.int64)
    Dd = ((1 - A) & (1 - B)).astype(np.int64)
    q = 2 * S - 2 * Dd
    H, V = layer_one(S)
    div = H - np.roll(H, 1, 1) + V - np.roll(V, 1, 0)
    return S, q, H, V, div


def repair_feasible(q, H, V, div, K):
    R, C = q.shape
    N = R * C
    dp = np.maximum(0, q - div).ravel(); dm = np.maximum(0, div - q).ravel()
    idx = np.arange(N).reshape(R, C)
    tail = np.concatenate([idx.ravel(), idx.ravel()])
    head = np.concatenate([np.roll(idx, -1, 1).ravel(), np.roll(idx, -1, 0).ravel()])
    phi1 = np.concatenate([H.ravel(), V.ravel()])
    E = 2 * N
    # variables: f[t, e, s] (s = 0: tail->head, 1: head->tail), t < K; a[t, x], t = 1..K
    nf = K * E * 2
    na = K * N
    fid = lambda t, e, s: (t * E + e) * 2 + s            # noqa: E731
    aid = lambda t, x: nf + (t - 1) * N + x               # noqa: E731
    rows, cols, vals, lo, hi = [], [], [], [], []
    r = 0
    # node balance per layer t = 0..K: inflow(t) (from moves of step t-1) = absorb(t) + outflow(t)
    e_ar = np.arange(E)
    for t in range(K + 1):
        for x_ in range(1):
            pass
        # build with vectorized lists
        rr = r + np.arange(N)
        if t < K:      # outflow at layer t: moves of step t leaving x
            rows += list(rr[tail]); cols += [fid(t, e, 0) for e in e_ar]; vals += [1] * E
            rows += list(rr[head]); cols += [fid(t, e, 1) for e in e_ar]; vals += [1] * E
        if t > 0:      # inflow: moves of step t-1 arriving at x
            rows += list(rr[head]); cols += [fid(t - 1, e, 0) for e in e_ar]; vals += [-1] * E
            rows += list(rr[tail]); cols += [fid(t - 1, e, 1) for e in e_ar]; vals += [-1] * E
            rows += list(rr); cols += [aid(t, x_) for x_ in range(N)]; vals += [1] * N
        b = dp.astype(float) if t == 0 else np.zeros(N)
        lo += list(b); hi += list(b)
        r += N
    # absorption total <= d-
    rr = r + np.arange(N)
    for t in range(1, K + 1):
        rows += list(rr); cols += [aid(t, x_) for x_ in range(N)]; vals += [1] * N
    lo += [0] * N; hi += list(dm.astype(float)); r += N
    # edge bundle: -1 - phi1 <= sum_t f(t, e, 0) - f(t, e, 1) <= 1 - phi1
    rr = r + e_ar
    for t in range(K):
        rows += list(rr); cols += [fid(t, e, 0) for e in e_ar]; vals += [1] * E
        rows += list(rr); cols += [fid(t, e, 1) for e in e_ar]; vals += [-1] * E
    lo += list((-1 - phi1).astype(float)); hi += list((1 - phi1).astype(float)); r += E
    M = sp.csr_matrix((vals, (rows, cols)), shape=(r, nf + na))
    res = milp(np.zeros(nf + na),
               constraints=LinearConstraint(M, lo, hi), bounds=Bounds(0, np.inf),
               integrality=np.ones(nf + na), options={'time_limit': 600})
    if res.status not in (0, 2):
        return None, int(dp.sum())          # time limit: undecided
    return res.status == 0, int(dp.sum())


def least_k(args):
    A, B, kmax = args
    S, q, H, V, div = charges(A, B)
    if (div >= q).all():
        return 0, A.shape, 0
    for K in range(1, kmax + 1):
        ok, tot = repair_feasible(q, H, V, div, K)
        if ok is None:
            return ('undecided', K), A.shape, tot
        if ok:
            return K, A.shape, tot
    return None, A.shape, tot


def main(maxcells, kmax, workers=3):
    from multiprocessing import Pool
    t0 = time.time()
    dist = Counter(); by_size = {}
    todo = [(A, B, kmax) for A, B in D.configs(30, half_only=True) if A.size <= maxcells]
    with Pool(workers) as pool:
        for K, shape, tot in pool.imap_unordered(least_k, todo):
            dist[K] += 1
            by_size.setdefault(shape, Counter())[K] += 1
    print(f"{len(todo)} density-1/2 configurations (arrays <= {maxcells} cells), {time.time() - t0:.0f}s")
    print(f"  least K (None: > {kmax}): {dict(sorted(dist.items(), key=str))}")
    for shape in sorted(by_size, key=lambda t: t[0] * t[1]):
        print(f"  {shape[0]}x{shape[1]}: {dict(sorted(by_size[shape].items(), key=str))}")


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300, int(sys.argv[2]) if len(sys.argv) > 2 else 8,
         int(sys.argv[3]) if len(sys.argv) > 3 else 3)
