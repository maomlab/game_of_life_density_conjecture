"""Does a second-layer violator extend to a real configuration? (ROADMAP track B, 2026-11-28)

Find a violating patch with layer2_sat (radius R, X in an M x M box), fix the cells within
distance R + 2 of the box (all the violation depends on: the charges there and the rule's
contexts), place them on an N x N torus and ask SAT for a period-2 completion (Life in both
directions everywhere).  If one exists, repair it with the 1x4 rule (defect_transport.repair) and
report the longest repair path.
usage (from search/): python3 layer2_extend.py R M N [N ...]"""
import os
import sys
import time
import numpy as np
from pysat.solvers import Cadical153
from pysat.formula import IDPool

os.environ.setdefault('CTX', '1x4')
import defect_transport as T     # noqa: E402
import layer2_sat as L2          # noqa: E402

LIFE = L2.LIFE


def torus_completion(core, N):
    """core: dict (i, j) -> (a, b) on the torus; returns arrays or None."""
    pool = IDPool()
    x = {(i, j, t): pool.id((i, j, t)) for i in range(N) for j in range(N) for t in (0, 1)}
    X = lambda i, j, t: x[(i % N, j % N, t)]      # noqa: E731
    cl = []
    for i in range(N):
        for j in range(N):
            nb = [(i + a, j + b) for a in (-1, 0, 1) for b in (-1, 0, 1) if a or b]
            for t in (0, 1):
                for mask in range(512):
                    c, n = mask & 1, bin(mask >> 1).count('1')
                    nx = 1 - LIFE(c, n)
                    cl.append([(-1 if c else 1) * X(i, j, t)] +
                              [(-1 if (mask >> (k + 1)) & 1 else 1) * X(a, b, t) for k, (a, b) in enumerate(nb)] +
                              [(-1 if nx else 1) * X(i, j, 1 - t)])
    for (i, j), (a, b) in core.items():
        cl += [[X(i, j, 0) if a else -X(i, j, 0)], [X(i, j, 1) if b else -X(i, j, 1)]]
    s = Cadical153(bootstrap_with=cl)
    if not s.solve():
        return None
    m = set(l for l in s.get_model() if l > 0)
    A = np.array([[int(x[(i, j, 0)] in m) for j in range(N)] for i in range(N)], dtype=np.int64)
    B = np.array([[int(x[(i, j, 1)] in m) for j in range(N)] for i in range(N)], dtype=np.int64)
    return A, B


def main(R, M, Ns):
    tab = L2.rule_tables()
    rule = T.fit(22)
    cl, x, Xv, W = L2.build(R, M, tab)
    s = Cadical153(bootstrap_with=cl)
    assert s.solve(), "no violating patch"
    mdl = set(l for l in s.get_model() if l > 0)
    K = R + 3
    lo, hi = K + 1 - R - 2, K + 1 + M + R + 2
    for N in Ns:
        core = {(i - lo, j - lo): (int(x[(i, j, 0)] in mdl), int(x[(i, j, 1)] in mdl))
                for i in range(lo, hi) for j in range(lo, hi)}
        t0 = time.time()
        res = torus_completion(core, N)
        if res is None:
            print(f"R = {R}, M = {M}: core {hi - lo} x {hi - lo} on the {N} x {N} torus: no completion ({time.time() - t0:.0f}s)", flush=True)
            continue
        A, B = res
        st, defect, cost, mass, longest = T.repair(A, B, rule)
        print(f"R = {R}, M = {M}: core {hi - lo} x {hi - lo} on the {N} x {N} torus: COMPLETED "
              f"(density {(A.sum() + B.sum()) / (2 * A.size):.3f}); repair {st}, longest path {longest}, "
              f"mean {cost / mass if mass else 0:.2f} ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), [int(a) for a in sys.argv[3:]])
