"""Can the flux polygon be a point? (paper/height_functions_period2, q:point; 2026-12-01)

P(sigma) is the projection of the fractional saturated-orientation polytope to (Fv, Fh); it is a
point iff both coordinate ranges are degenerate (two pairs of LPs).  Tested on random density-1/2
tori from closed walks in the critical graphs of vertical period w (as in hb_discrepancy).
usage (from search/): python3 hb_flux_point.py [SAMPLES [L]]"""
import sys
import time
from collections import Counter, deque
import numpy as np

import p2_critical as PC
import hb_discrepancy as HD
import hb_flux as HF


def random_walk_torus(crit, comps, succ, lab, k, L, rng):
    vs, V = comps[k]
    start = vs[rng.integers(len(vs))]
    walk = [start]
    for _ in range(L):
        nxt = [v for v, _c in succ[walk[-1]] if lab[v] == k]
        walk.append(nxt[rng.integers(len(nxt))])
    prev = {walk[-1]: None}; dq = deque([walk[-1]])
    while start not in prev:
        u = dq.popleft()
        for v, _c in succ[u]:
            if lab[v] == k and v not in prev:
                prev[v] = u; dq.append(v)
    back = []; u = start
    while u != walk[-1]:
        back.append(u); u = prev[u]
    walk = walk + back[::-1][:-1] if back else walk[:-1]
    return HD.to_config(crit, walk)


def main(samples=20, L=60, ws=(4, 5, 6), seed=3):
    rng = np.random.default_rng(seed)
    t0 = time.time()
    for w in ws:
        crit = PC.critical(w, verbose=False)
        comps, succ, lab = HD.components(crit)
        big = [k for k, (vs, V) in comps.items() if len(vs) > 4]
        st = Counter()
        for i in range(samples):
            A, B = random_walk_torus(crit, comps, succ, lab, big[i % len(big)], L, rng)
            A, B = A.astype(np.int64), B.astype(np.int64)
            M, rhs, fv, fh, R, C, head, tail = HF.model(A, B)
            rv = HF.lp_range(M, rhs, fv); rh = HF.lp_range(M, rhs, fh)
            if rv is None or rh is None:
                st['infeasible'] += 1
                continue
            dv, dh = rv[1] - rv[0] < 1e-7, rh[1] - rh[0] < 1e-7
            st[{(True, True): 'point', (True, False): 'Fv frozen', (False, True): 'Fh frozen',
                (False, False): '2-dimensional'}[(dv, dh)]] += 1
            if dv and dh:
                np.savez_compressed(f"logs/flux_point_w{w}_{i}.npz", A=A.astype(np.uint8), B=B.astype(np.uint8))
        print(f"w = {w}: {samples} random tori (~{L} columns): {dict(st)} ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20, int(sys.argv[2]) if len(sys.argv) > 2 else 60)
