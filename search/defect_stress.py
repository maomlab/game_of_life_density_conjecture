"""Stress test for defect transport on configurations unlike the fit data (ROADMAP track B).

Random period-2 configurations on R x R tori, by SAT with a sparse random seed set of stator and
dead cells (Life in both directions everywhere); DENSE=1 adds, for every 4 x 4 block, #S >= #D - 1 (pushing towards density
1/2, where HB is tight).  The 1x4 rule is fitted as in defect_transport.py; each configuration is
repaired and the longest repair path reported.  Also the H1 counterexample (20 x 20 torus).
usage (from search/): [DENSE=1] python3 defect_stress.py NFIT R COUNT"""
import json
import os
import random
import sys
import numpy as np
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

os.environ.setdefault('CTX', '1x4')
import defect_transport as T     # noqa: E402


def life(c, n):
    return int(n == 3 or (c and n == 2))


def random_config(R, seed, dense):
    pool = IDPool()
    x = {(r, c, t): pool.id((r, c, t)) for r in range(R) for c in range(R) for t in (0, 1)}
    X = lambda r, c, t: x[(r % R, c % R, t)]                     # noqa: E731
    cl = []
    for r in range(R):
        for c in range(R):
            nb = [(r + a, c + b) for a in (-1, 0, 1) for b in (-1, 0, 1) if a or b]
            for t in (0, 1):
                for mask in range(512):
                    v, m = mask & 1, bin(mask >> 1).count('1')
                    for nx in (0, 1):
                        if life(v, m) != nx:
                            cl.append([(-1 if v else 1) * X(r, c, t)] +
                                      [(-1 if (mask >> (k + 1)) & 1 else 1) * X(a, b, t) for k, (a, b) in enumerate(nb)] +
                                      [(-1 if nx else 1) * X(r, c, 1 - t)])
    if dense:
        S = {(r, c): pool.id(('s', r, c)) for r in range(R) for c in range(R)}
        Dd = {(r, c): pool.id(('d', r, c)) for r in range(R) for c in range(R)}
        for (r, c) in S:
            a, b = x[(r, c, 0)], x[(r, c, 1)]
            cl += [[-S[(r, c)], a], [-S[(r, c)], b], [Dd[(r, c)], a, b]]
        for r in range(0, R, 4):
            for c in range(0, R, 4):
                blk = [(r + i, c + j) for i in range(4) for j in range(4)]
                # #S - #D >= -1  <=>  sum(not S) + sum(D) <= 17
                cl += CardEnc.atmost(lits=[-S[v] for v in blk] + [Dd[v] for v in blk], bound=17, vpool=pool,
                                     encoding=EncType.totalizer).clauses
    s = Cadical153(bootstrap_with=cl)
    # Random decision phases made CaDiCaL take hours at 24 x 24.  Instead fix a sparse random set of
    # cells (3%) to stator or dead and solve; on UNSAT, halve the seed set.
    rng = random.Random(seed)
    cells = [(r, c) for r in range(R) for c in range(R)]
    rng.shuffle(cells)
    k = max(1, len(cells) // 30)
    while True:
        ass = []
        for (r, c) in cells[:k]:
            b = rng.random() < 0.5
            ass += [x[(r, c, 0)] * (1 if b else -1), x[(r, c, 1)] * (1 if b else -1)]
        if s.solve(assumptions=ass) or k == 0:
            break
        k //= 2
    mdl = set(l for l in s.get_model() if l > 0)
    A = np.array([[int(x[(r, c, 0)] in mdl) for c in range(R)] for r in range(R)], dtype=np.int64)
    B = np.array([[int(x[(r, c, 1)] in mdl) for c in range(R)] for r in range(R)], dtype=np.int64)
    return A, B


def main(nfit, R, count):
    rule = T.fit(nfit)
    d = json.load(open(os.path.join(os.path.dirname(__file__), '..', 'src', 'gol_density', 'data', 'h1_counterexamples.json')))
    rows = list(d.values())[0]["rows"]
    A = np.array([[1 if ch in 'SX' else 0 for ch in r] for r in rows], dtype=np.int64)
    B = np.array([[1 if ch in 'SY' else 0 for ch in r] for r in rows], dtype=np.int64)
    st, defect, cost, mass, longest = T.repair(A, B, rule)
    print(f"H1 counterexample 20x20: {st}, defect/cell {defect / A.size:.4f}, longest repair path {longest}, "
          f"mean {cost / mass if mass else 0:.2f}", flush=True)
    dense = bool(os.environ.get('DENSE'))
    import time
    for k in range(count):
        t0 = time.time()
        A, B = random_config(R, k, dense)
        print(f"  generated in {time.time() - t0:.1f}s", flush=True)
        S, Dn = int((A & B).sum()), int(((1 - A) & (1 - B)).sum())
        st, defect, cost, mass, longest = T.repair(A, B, rule)
        print(f"random {R}x{R} #{k}{' (dense)' if dense else ''}: density {(A.sum() + B.sum()) / (2 * A.size):.3f}, "
              f"#S {S} #D {Dn}; {st}; defect/cell {defect / A.size:.4f}; longest repair path {longest}, "
              f"mean {cost / mass if mass else 0:.2f}", flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
