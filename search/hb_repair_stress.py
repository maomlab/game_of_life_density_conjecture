"""Stress test of bounded repair with capacities on real tori (E4 of
paper/height_functions_period2; 2026-11-29).

layer2_sat (RULE=still, TORUS=N) finds real N x N period-2 configurations in which the shortfall of
the still-life rule in a set X (in an M x M box) exceeds the surplus within distance R: such
configurations need repair paths longer than R.  Each solution is a real periodic configuration;
hb_repair computes the least K for which a repair with capacities exists.  Solutions are blocked
one by one to sample many.
usage (from search/): python3 hb_repair_stress.py N R M SAMPLES [KMAX]"""
import os
import sys as _sys
ARGV = list(_sys.argv)
import sys
import time
from collections import Counter
import numpy as np

os.environ['RULE'] = 'still'
import layer2_sat as L2          # noqa: E402
from hb_repair import charges, repair_feasible     # noqa: E402
from pysat.solvers import Cadical153     # noqa: E402


def least_k(A, B, kmax):
    S, q, H, V, div = charges(A, B)
    if (div >= q).all():
        return 0
    for K in range(1, kmax + 1):
        ok, _ = repair_feasible(q, H, V, div, K)
        if ok is None:
            return f'undecided at {K}'
        if ok:
            return K
    return None


def main(N, R, M, samples, kmax):
    t0 = time.time()
    tab = L2.rule_tables()
    cl, x, X, W = L2.build(R, M, tab, N)
    s = Cadical153(bootstrap_with=cl)
    xs = [x[(i, j, t)] for i in range(N) for j in range(N) for t in (0, 1)]
    dist = Counter(); n = 0; worst = None
    while n < samples and s.solve():
        mdl = set(l for l in s.get_model() if l > 0)
        A = np.array([[int(x[(i, j, 0)] in mdl) for j in range(N)] for i in range(N)], dtype=np.int64)
        B = np.array([[int(x[(i, j, 1)] in mdl) for j in range(N)] for i in range(N)], dtype=np.int64)
        K = least_k(A, B, kmax)
        dist[K] += 1; n += 1
        if isinstance(K, int) and (worst is None or K > worst[0]):
            worst = (K, A, B)
        s.add_clause([-v if v in mdl else v for v in xs])          # block this configuration
    print(f"N = {N}, R = {R}, X in {M} x {M}: {n} real configurations with no capacity-free repair "
          f"within distance {R}; least K with capacities: {dict(sorted(dist.items(), key=str))} "
          f"({time.time() - t0:.0f}s)", flush=True)
    if worst is not None:
        A, B = worst[1], worst[2]
        print(f"  a configuration with K = {worst[0]} (S stator, . dead, a/b rotors):")
        for i in range(N):
            print("    " + ''.join('S' if A[i, j] and B[i, j] else '.' if not A[i, j] and not B[i, j]
                                   else 'a' if A[i, j] else 'b' for j in range(N)))


if __name__ == '__main__':
    a = [int(v) for v in ARGV[1:]]
    main(a[0], a[1], a[2], a[3], a[4] if len(a) > 4 else 8)
