"""Excess along an interface with the double stripes (ROADMAP, track B step 4, conjecture S5).

The double stripes (B = complement of A) have no stators and no dead cells.  If the cells next to a
double-stripe region can carry positive excess #S - #D per unit of length, then no matching of
stators to dead cells at bounded radius can exist there (the dead cells would all have to come from
one side), while the density conjecture is untouched.

Setting: rows periodic with period P (vertical period), columns 0 .. BAND + RHO + MARGIN.  Columns
0 .. BAND-1 are forced complementary (B = not A).  Life (both directions) holds at every cell of
columns 1 .. BAND + RHO + MARGIN - 1; the last column is free.  Maximize #S - #D over the zone of
columns BAND .. BAND + RHO - 1, and report it per row.  Every real configuration of vertical
period P with such a band satisfies the clauses, so the result bounds the interface excess.
CONTROL=1: no band (columns 0 .. BAND-1 free, Life still imposed there), for comparison.
usage (from search/): [BAND=4] [MARGIN=2] [CONTROL=1] python3 interface_sat.py P RHO [RHO ...]"""
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import ITotalizer
from pysat.formula import IDPool

BAND = int(os.environ.get('BAND', 4))
MARGIN = int(os.environ.get('MARGIN', 2))


def life(c, n):
    return int(n == 3 or (c and n == 2))


def solve(P, rho):
    pool = IDPool()
    C = BAND + rho + MARGIN + 1
    x = {(r, c, t): pool.id(('x', r, c, t)) for r in range(P) for c in range(C) for t in (0, 1)}
    X = lambda r, c, t: x[(r % P, c, t)]
    cl = []
    for r in range(P):
        for c in range(1, C - 1):
            nb = [(r + dr, c + dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1) if dr or dc]
            for t in (0, 1):
                for mask in range(1 << 9):
                    v, m = mask & 1, bin(mask >> 1).count('1')
                    for nxt in (0, 1):
                        if life(v, m) != nxt:
                            lits = [(-1 if v else 1) * X(r, c, t)]
                            lits += [(-1 if (mask >> (k + 1)) & 1 else 1) * X(a, b, t) for k, (a, b) in enumerate(nb)]
                            lits.append((-1 if nxt else 1) * X(r, c, 1 - t))
                            cl.append(lits)
    if not os.environ.get('CONTROL'):
        for r in range(P):
            for c in range(BAND):
                cl += [[x[(r, c, 0)], x[(r, c, 1)]], [-x[(r, c, 0)], -x[(r, c, 1)]]]
    zone = [(r, c) for r in range(P) for c in range(BAND, BAND + rho)]
    S = {v: pool.id(('s',) + v) for v in zone}
    D = {v: pool.id(('d',) + v) for v in zone}
    for v in zone:
        cl += [[-S[v], x[v + (0,)]], [-S[v], x[v + (1,)]], [D[v], x[v + (0,)], x[v + (1,)]]]
    N = len(zone)
    tot = ITotalizer(lits=[-S[v] for v in zone] + [D[v] for v in zone], ubound=2 * N, top_id=pool.top)
    s = Cadical153(bootstrap_with=cl + tot.cnf.clauses)
    t0 = time.time()
    if not s.solve():
        return None, time.time() - t0, None
    while True:
        m = set(l for l in s.get_model() if l > 0)
        ex = sum(1 for v in zone if x[v + (0,)] in m and x[v + (1,)] in m) - \
             sum(1 for v in zone if x[v + (0,)] not in m and x[v + (1,)] not in m)
        best, mdl = ex, m
        b = N - ex - 1
        if b < 0 or not s.solve(assumptions=[-tot.rhs[b]]):
            break
    pic = [''.join('S' if x[(r, c, 0)] in mdl and x[(r, c, 1)] in mdl else
                   '.' if x[(r, c, 0)] not in mdl and x[(r, c, 1)] not in mdl else
                   'a' if x[(r, c, 0)] in mdl else 'b' for c in range(C)) for r in range(P)]
    return best, time.time() - t0, pic


if __name__ == '__main__':
    P = int(sys.argv[1])
    for rho in map(int, sys.argv[2:]):
        best, dt, pic = solve(P, rho)
        tag = "no band (control)" if os.environ.get('CONTROL') else f"double-stripe band of {BAND} columns"
        if best is None:
            print(f"P = {P}, zone {rho} columns, {tag}: infeasible ({dt:.1f}s)", flush=True)
            continue
        print(f"P = {P}, zone {rho} columns, {tag}: max excess {best} = {best / P:.3f} per row ({dt:.1f}s)", flush=True)
        for row in pic:
            print("   ", row)
