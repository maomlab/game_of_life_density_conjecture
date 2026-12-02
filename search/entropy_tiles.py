"""Positive entropy of density-1/2 period-2 configurations by freely tiling two patches
(paper/height_functions_period2, q:rough(a); 2026-12-01).

Find two a x b patches X != Y (two generations each) with #S = #D in each, such that every
arrangement of copies of X and Y in the plane (any choice per tile) is a period-2 configuration.
The Life rule at a cell depends on its 3 x 3 neighbourhood, which meets at most a 2 x 2 block of
tiles when a, b >= 2, so it suffices that all 16 arrangements on the 2a x 2b torus of 2 x 2 tiles are
valid.  Then every arrangement has density exactly 1/2, and the number of distinct n x n patterns
grows like 2^(n^2/(ab)): the density-1/2 configurations have topological entropy >= log 2 / (ab).
usage (from search/): [ROTORS=1] python3 entropy_tiles.py [MAXAREA]"""
import itertools
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import os

ROTORS = os.environ.get('ROTORS') == '1'   # require a rotor in each tile (genuine period 2)


def life(c, n):
    return 1 if (n == 3 or (c and n == 2)) else 0


def build(a, b):
    pool = IDPool()
    X = {(s, i, j, t): pool.id(('x', s, i, j, t)) for s in (0, 1) for i in range(a) for j in range(b) for t in (0, 1)}
    cl = set()
    for arr in itertools.product((0, 1), repeat=4):          # tiles (0,0), (0,1), (1,0), (1,1)
        R, C = 2 * a, 2 * b

        def var(i, j, t):
            i, j = i % R, j % C
            s = arr[2 * (i // a) + (j // b)]
            return X[(s, i % a, j % b, t)]
        for i in range(R):
            for j in range(C):
                nb = [(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
                for t in (0, 1):
                    cv = var(i, j, t); nv = [var(p, q, t) for p, q in nb]; tv = var(i, j, 1 - t)
                    for mask in range(1 << 9):
                        c, n = mask & 1, bin(mask >> 1).count('1')
                        wrong = 1 - life(c, n)          # forbid: this neighbourhood and the wrong next state
                        lits = [(-1 if c else 1) * cv] + [(-1 if (mask >> (k + 1)) & 1 else 1) * v for k, v in enumerate(nv)]
                        lits.append((-1 if wrong else 1) * tv)
                        # a clause with complementary literals (repeated variables) is a tautology
                        if any(-l in lits for l in lits):
                            continue
                        cl.add(tuple(sorted(set(lits))))
    cl = [list(c) for c in cl]
    for s in (0, 1):                           # #S = #D: sum of both generations = a b
        lits = [X[(s, i, j, t)] for i in range(a) for j in range(b) for t in (0, 1)]
        enc = CardEnc.equals(lits=lits, bound=a * b, vpool=pool, encoding=EncType.seqcounter)
        cl += enc.clauses
    if ROTORS:                                 # each tile has a rotor (a cell alive in exactly one generation)
        for s in (0, 1):
            rot = []
            for i in range(a):
                for j in range(b):
                    r = pool.id(('r', s, i, j)); x0, x1 = X[(s, i, j, 0)], X[(s, i, j, 1)]
                    cl += [[-r, x0, x1], [-r, -x0, -x1]]
                    rot.append(r)
            cl.append(rot)
    diff = []
    for i in range(a):
        for j in range(b):
            for t in (0, 1):
                d = pool.id(('d', i, j, t)); x0, x1 = X[(0, i, j, t)], X[(1, i, j, t)]
                cl += [[-d, x0, x1], [-d, -x0, -x1]]           # d -> x0 != x1
                diff.append(d)
    cl.append(diff)
    return cl, X


def picture(model, X, s, a, b):
    m = set(l for l in model if l > 0)
    rows = []
    for i in range(a):
        rows.append("".join("S" if X[(s, i, j, 0)] in m and X[(s, i, j, 1)] in m else
                            "." if X[(s, i, j, 0)] not in m and X[(s, i, j, 1)] not in m else
                            "a" if X[(s, i, j, 0)] in m else "b" for j in range(b)))
    return rows


def main(maxarea=36):
    t0 = time.time()
    sizes = sorted({(a, b) for a in range(2, 9) for b in range(a, 9) if a * b <= maxarea}, key=lambda s: (s[0] * s[1], s))
    for a, b in sizes:
        cl, X = build(a, b)
        with Cadical153(bootstrap_with=cl) as S:
            r = S.solve()
            print(f"{a} x {b}: {'SAT' if r else 'UNSAT'} ({len(cl)} clauses, {time.time() - t0:.0f}s)", flush=True)
            if r:
                m = S.get_model()
                px, py = picture(m, X, 0, a, b), picture(m, X, 1, a, b)
                for u, v in zip(px, py):
                    print(f"    {u}   {v}")
                print(f"  => entropy of density-1/2 configurations >= log 2 / {a * b} = {0.693147 / (a * b):.4f} per cell")
                return a, b, m, X


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 36)
