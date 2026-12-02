"""Positive entropy of density-1/2 configurations of exact period 2 (paper/height_functions_period2,
q:rough(a); 2026-12-02).

entropy_tiles.py finds two a x b still-life patches X != Y that tile freely (entropy >= log2/(ab)).
Freely tiling pairs with a rotor in every tile do not exist up to area 40.  Weaker and enough: three
a x b patches X != Y and Z, each with #S = #D, Z containing a rotor, such that every tiling with Z
at the tiles (2i, 2j) and X or Y (any choice) elsewhere is a period-2 configuration.  Every 2 x 2
block of tiles then contains exactly one Z, in one of four positions, so it suffices that the
4 x 8 = 32 arrangements on the 2a x 2b torus (Z at one tile, X or Y at the other three) are valid.
Every such tiling has density 1/2 and period exactly 2, and there are 2^(3/4 n^2/(ab)) of them on
n x n: entropy >= (3/4) log 2 / (ab).
MODE=band: Z fills every other row of tiles instead (Z next to Z horizontally), X or Y freely in the
rows between: the 4 arrangements with tile row 0 = Z Z suffice, and entropy >= (1/2) log 2 / (ab).
usage (from search/): [MODE=band] python3 entropy_tiles_rotor.py [MAXAREA [MINAREA]]"""
import itertools
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

from entropy_tiles import life

BAND = os.environ.get('MODE') == 'band'


def build(a, b):
    pool = IDPool()
    X = {(s, i, j, t): pool.id(('x', s, i, j, t)) for s in (0, 1, 2) for i in range(a) for j in range(b) for t in (0, 1)}
    cl = set()
    if BAND:
        arrs = [[2, 2] + list(rest) for rest in itertools.product((0, 1), repeat=2)]
    else:
        arrs = []
        for zpos in range(4):
            for rest in itertools.product((0, 1), repeat=3):
                arr = list(rest); arr.insert(zpos, 2); arrs.append(arr)
    for arr in arrs:
        if True:
            R, C = 2 * a, 2 * b

            def var(i, j, t):
                i, j = i % R, j % C
                return X[(arr[2 * (i // a) + (j // b)], i % a, j % b, t)]
            for i in range(R):
                for j in range(C):
                    nb = [(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
                    for t in (0, 1):
                        cv = var(i, j, t); nv = [var(p, q, t) for p, q in nb]; tv = var(i, j, 1 - t)
                        for mask in range(1 << 9):
                            c, n = mask & 1, bin(mask >> 1).count('1')
                            wrong = 1 - life(c, n)
                            lits = [(-1 if c else 1) * cv] + [(-1 if (mask >> (k + 1)) & 1 else 1) * v for k, v in enumerate(nv)]
                            lits.append((-1 if wrong else 1) * tv)
                            if any(-l in lits for l in lits):
                                continue
                            cl.add(tuple(sorted(set(lits))))
    cl = [list(c) for c in cl]
    for s in (0, 1, 2):
        lits = [X[(s, i, j, t)] for i in range(a) for j in range(b) for t in (0, 1)]
        cl += CardEnc.equals(lits=lits, bound=a * b, vpool=pool, encoding=EncType.seqcounter).clauses
    rot = []                                   # Z has a rotor
    for i in range(a):
        for j in range(b):
            r = pool.id(('r', i, j)); x0, x1 = X[(2, i, j, 0)], X[(2, i, j, 1)]
            cl += [[-r, x0, x1], [-r, -x0, -x1]]
            rot.append(r)
    if os.environ.get('NOROTOR') != '1':     # NOROTOR=1: control (still-life solutions must appear)
        cl.append(rot)
    diff = []                                  # X != Y
    for i in range(a):
        for j in range(b):
            for t in (0, 1):
                d = pool.id(('d', i, j, t)); x0, x1 = X[(0, i, j, t)], X[(1, i, j, t)]
                cl += [[-d, x0, x1], [-d, -x0, -x1]]
                diff.append(d)
    cl.append(diff)
    return cl, X


def picture(model, X, s, a, b):
    m = set(l for l in model if l > 0)
    return ["".join("S" if X[(s, i, j, 0)] in m and X[(s, i, j, 1)] in m else
                    "." if X[(s, i, j, 0)] not in m and X[(s, i, j, 1)] not in m else
                    "a" if X[(s, i, j, 0)] in m else "b" for j in range(b)) for i in range(a)]


def main(maxarea=48, minarea=0):
    t0 = time.time()
    sizes = sorted({(a, b) for a in range(2, 9) for b in range(2 if BAND else a, 9) if minarea <= a * b <= maxarea},
                   key=lambda s: (s[0] * s[1], s))
    for a, b in sizes:
        cl, X = build(a, b)
        with Cadical153(bootstrap_with=cl) as S:
            r = S.solve()
            print(f"{a} x {b}: {'SAT' if r else 'UNSAT'} ({len(cl)} clauses, {time.time() - t0:.0f}s)", flush=True)
            if r:
                m = S.get_model()
                fr = "(1/2)" if BAND else "(3/4)"
                pics = [picture(m, X, s, a, b) for s in (0, 1, 2)]
                print("    X" + " " * b + "Y" + " " * b + "Z")
                for row in zip(*pics):
                    print("    " + "   ".join(row))
                print(f"  => entropy of exact-period-2 density-1/2 configurations >= {fr} log 2 / {a * b}"
                      f" = {(0.5 if BAND else 0.75) * 0.693147 / (a * b):.4f} per cell", flush=True)
                return a, b, m, X


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 48, int(sys.argv[2]) if len(sys.argv) > 2 else 0)
