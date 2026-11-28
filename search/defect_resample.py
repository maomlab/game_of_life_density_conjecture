"""Stress test for defect transport near density 1/2, by local resampling (ROADMAP track B).

Start from a known density-1/2 torus (the small density-1/2 cycles of p2_split.REPS, which are
2-periodic tori up to 32 x 32).  Each step frees a random W x W window and re-solves it by SAT with
everything outside fixed, Life in both directions at every cell of the window and its border, the
window different from before, and the window's excess #S - #D at least its old value minus SLACK
(default 1).  The walk moves through dense configurations that no enumeration has produced.  After
every STEP accepted moves the configuration is repaired with the 1x4 rule (defect_transport) and
the longest repair path is reported.
FLOOR=f: instead, keep the global excess #S - #D of the torus >= f (a window may lose whatever
the torus has above the floor).  With SLACK=1 the walk from a density-1/2 torus almost never moved
(no accepted move in 10 h on three tori).
REP_INDEX 0-8: the small density-1/2 cycles of p2_split.REPS; 9, 10, 11: the witnesses
((10,1), (7,4), 8x14 torus).
usage (from search/): [W=6] [SLACK=1 | FLOOR=f] python3 defect_resample.py NFIT REP_INDEX MOVES STEP"""
import os
import random
import sys
import time
import numpy as np
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

os.environ.setdefault('CTX', '1x4')
import defect_transport as T     # noqa: E402

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'torus'))
W = int(os.environ.get('W', 6))
SLACK = int(os.environ.get('SLACK', 1))
FLOOR = os.environ.get('FLOOR')          # global floor on #S - #D (overrides SLACK when set)


def life(c, n):
    return int(n == 3 or (c and n == 2))


def resample(A, B, r0, c0, rng, slack=None):
    R, C = A.shape
    pool = IDPool()
    win = {((r0 + i) % R, (c0 + j) % C) for i in range(W) for j in range(W)}
    var = {(p, t): pool.id((p, t)) for p in win for t in (0, 1)}

    def lit(p, t, val):                       # literal "cell p in generation t has value val"
        return None

    def L(p, t):                              # (is_var, value-or-var)
        p = (p[0] % R, p[1] % C)
        if p in win:
            return True, var[(p, t)]
        return False, int((A if t == 0 else B)[p])

    cl = []
    check = {((r0 + i) % R, (c0 + j) % C) for i in range(-1, W + 1) for j in range(-1, W + 1)}
    for p in check:
        nb = [(p[0] + a, p[1] + b) for a in (-1, 0, 1) for b in (-1, 0, 1) if a or b]
        for t in (0, 1):
            for mask in range(512):
                v, m = mask & 1, bin(mask >> 1).count('1')
                for nx in (0, 1):
                    if life(v, m) == nx:
                        continue
                    clause, sat = [], False
                    for (q, tt, want) in [(p, t, v)] + [(q, t, (mask >> (k + 1)) & 1) for k, q in enumerate(nb)] + [(p, 1 - t, nx)]:
                        isv, val = L(q, tt)
                        if isv:
                            clause.append(-val if want else val)
                        elif val != want:
                            sat = True
                            break
                    if not sat:
                        if not clause:
                            return None           # the fixed part is already inconsistent (cannot happen)
                        cl.append(clause)
    old = [var[(p, t)] if (A if t == 0 else B)[p] else -var[(p, t)] for p in win for t in (0, 1)]
    if not os.environ.get('NODIFF'):              # (NODIFF: a control, the old window must be a solution)
        cl.append([-l for l in old])              # a different window
    S = {p: pool.id(('s', p)) for p in win}
    D = {p: pool.id(('d', p)) for p in win}
    for p in win:
        a, b = var[(p, 0)], var[(p, 1)]
        cl += [[-S[p], a], [-S[p], b], [D[p], a, b]]
    ex_old = sum(int(A[p] and B[p]) - int(not A[p] and not B[p]) for p in win)
    # excess >= ex_old - SLACK  <=>  sum(not S) + sum(D) <= |win| - ex_old + SLACK
    sl = SLACK if slack is None else slack
    cl += CardEnc.atmost(lits=[-S[p] for p in win] + [D[p] for p in win], bound=len(win) - ex_old + sl,
                         vpool=pool, encoding=EncType.totalizer).clauses
    s = Cadical153(bootstrap_with=cl)
    s.set_phases([v if rng.random() < 0.5 else -v for v in var.values()])
    if not s.solve():
        return None
    mdl = set(l for l in s.get_model() if l > 0)
    A2, B2 = A.copy(), B.copy()
    for p in win:
        A2[p] = int(var[(p, 0)] in mdl)
        B2[p] = int(var[(p, 1)] in mdl)
    return A2, B2


def main(nfit, rep, moves, step):
    from p2_split import REPS
    from bg_defects import torus_to_square, step as life_step
    sys.argv = sys.argv[:1]
    rule = T.fit(nfit)
    tables = (T.lookup(rule, 'H'), T.lookup(rule, 'V'))
    if rep < len(REPS):
        g = torus_to_square(*REPS[rep]).astype(np.int64)
        A, B = g, life_step(g).astype(np.int64)
        name = f"REPS[{rep}] = {REPS[rep]}"
    else:                                     # REP_INDEX >= 9: the witnesses, in witnesses.json order
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
        from gol_density import witnesses
        name, w = list(witnesses.load().items())[rep - len(REPS)]
        A, B, _ = witnesses.arrays(w)
        A, B = A.astype(np.int64), B.astype(np.int64)
    rng = random.Random(rep)
    R, C = A.shape
    print(f"start: {name}, torus {R}x{C}, window {W}, slack {SLACK}, floor {FLOOR}", flush=True)
    acc, tried, t0 = 0, 0, time.time()
    while acc < moves:
        tried += 1
        slack = None
        if FLOOR is not None:                 # the window may lose what the torus has above the floor
            g = int((A & B).sum()) - int(((1 - A) & (1 - B)).sum())
            slack = max(0, g - int(FLOOR))
        res = resample(A, B, rng.randrange(R), rng.randrange(C), rng, slack)
        if tried % 200 == 0:
            print(f"  tried {tried}, accepted {acc} ({time.time() - t0:.0f}s)", flush=True)
        if res is None:
            continue
        A, B = res
        acc += 1
        if acc % step == 0:
            assert (life_step(A) == B).all() and (life_step(B) == A).all()
            ns, nd = int((A & B).sum()), int(((1 - A) & (1 - B)).sum())
            st, defect, cost, mass, longest = T.repair(A, B, rule, tables)
            print(f"move {acc} (tried {tried}): #S {ns} #D {nd} density {(A.sum() + B.sum()) / (2 * A.size):.4f}; "
                  f"{st}; defect/cell {defect / A.size:.4f}; longest repair path {longest}, "
                  f"mean {cost / mass if mass else 0:.2f} ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
