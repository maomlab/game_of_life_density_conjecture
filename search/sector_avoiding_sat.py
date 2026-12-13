"""B.2 / B.9 (2026-12-12): the densest period-2 configuration on an R x C torus with no pair window in a
class set (default: the 165 certified classes), by SAT (CaDiCaL) with a cardinality bound on the live
cells of both generations, raised until UNSAT.  "Outside phases" ([BS conj:thin] is false: they exist,
`sector_avoiding_tori.py`); this measures how close to density 1/2 they come.

usage: [DEFECT=1] [SHEAR=s] [CLASSES=...json] [TLIM=seconds] python3 search/sector_avoiding_sat.py RxC [RxC ...]"""
import json
import os
import sys
import time

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
# (2026-12-12, B.9 / Peierls evidence) DEFECT=1: forbid the set at the origin only, i.e. the densest
# configuration with at least one window outside it (the cheapest defect on the torus)
DEFECT = bool(os.environ.get('DEFECT'))


def forbidden_codes(cf):
    can = pairwin.canon_table()
    reps = {int(can[int(c)]) for c in json.load(open(cf))}
    adm = pairwin.admissible_table()
    codes = np.flatnonzero(np.isin(can, list(reps)) & adm)
    return [int(c) for c in codes]


def solve(R, C, shear, forb, tlim):
    pool = IDPool()

    def cell(r, c):
        q, r0 = divmod(r, R)
        return r0, (c - q * shear) % C
    x = {(r, c, t): pool.id(('x', r, c, t)) for r in range(R) for c in range(C) for t in (0, 1)}
    X = lambda r, c, t: x[cell(r, c) + (t,)]   # noqa: E731
    cl = []
    for r in range(R):
        for c in range(C):
            nb = [(r + dr, c + dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1) if dr or dc]
            for t in (0, 1):
                for mask in range(1 << 9):
                    v, m = mask & 1, bin(mask >> 1).count('1')
                    nxt = int(m == 3 or (v and m == 2))
                    lits = [(-X(r, c, t) if v else X(r, c, t))]
                    lits += [(-X(a, b, t) if (mask >> (k + 1)) & 1 else X(a, b, t)) for k, (a, b) in enumerate(nb)]
                    lits.append(X(r, c, 1 - t) if nxt else -X(r, c, 1 - t))
                    cl.append(lits)
            # no window of the class set centred here: bit (i, j, t) of a code is the cell at row
            # offset j, column offset i (pairwin.window_codes)
            bl = [(pairwin.bit_index(i, j, t), X(r + j, c + i, t)) for (i, j, t) in pairwin.PAIR]
            if DEFECT and (r, c) != (0, 0):
                continue
            for code in forb:
                cl.append([(-v if (code >> b) & 1 else v) for b, v in bl])
    live = [x[(r, c, t)] for r in range(R) for c in range(C) for t in (0, 1)]
    N = R * C
    lo, best, bestA = 0, None, None
    k = 1
    t0 = time.time()
    while k <= 2 * N:
        card = CardEnc.atleast(live, bound=k, vpool=pool, encoding=EncType.seqcounter)
        with Cadical195(bootstrap_with=cl + card.clauses) as s:
            # (2026-12-13) PySAT's CaDiCaL cannot be interrupted: the time limit is checked between
            # calls, and every improvement is printed at once, so an outer `timeout` loses nothing
            ok = s.solve()
            if not ok:
                break
            mdl = set(v for v in s.get_model() if v > 0)
            n = sum(1 for v in live if v in mdl)
            best = n
            bestA = [[(x[(r, c, 0)] in mdl, x[(r, c, 1)] in mdl) for c in range(C)] for r in range(R)]
            print(f'  {R}x{C}: density >= {n}/{2 * N} ({time.time() - t0:.0f}s) '
                  + '/'.join(''.join('S' if a and b else 'X' if a else 'Y' if b else '.' for a, b in row) for row in bestA),
                  flush=True)
            k = n + 1
        if time.time() - t0 > tlim:
            return best, bestA, False
    return best, bestA, True


def main():
    cf = os.environ.get('CLASSES', os.path.join(ROOT, 'runs/strip-eps3-A3x3/union_A3x3_eps3_classes.json'))
    shear = int(os.environ.get('SHEAR', '0'))
    tlim = float(os.environ.get('TLIM', '600'))
    forb = forbidden_codes(cf)
    print(f'{len(forb)} forbidden window codes ({cf}), shear {shear}', flush=True)
    for arg in sys.argv[1:]:
        R, C = (int(v) for v in arg.split('x'))
        t0 = time.time()
        best, A, exact = solve(R, C, shear, forb, tlim)
        N = R * C
        if best is None:
            print(f'{R}x{C}: no configuration avoids the set ({time.time() - t0:.0f}s)', flush=True)
            continue
        extra = ''
        if DEFECT:
            fs = set(forb)
            G = [[[A[r][c][t] for c in range(C)] for r in range(R)] for t in (0, 1)]
            nout = 0
            for r in range(R):
                for c in range(C):
                    code = 0
                    for (i, j, t) in pairwin.PAIR:
                        q, r0 = divmod(r + j, R)
                        if G[t][r0][(c + i - q * shear) % C]:
                            code |= 1 << pairwin.bit_index(i, j, t)
                    nout += code not in fs
            extra = f'; excess sum chi = {best - N}; {nout} windows outside the set'
        print(f'{R}x{C}: max density {best}/{2 * N} = {best / (2 * N):.4f}{"" if exact else " (lower bound, time limit)"}{extra} '
              f'({time.time() - t0:.0f}s)', flush=True)
        for row in A:
            print('  ' + ''.join('S' if a and b else 'X' if a else 'Y' if b else '.' for a, b in row), flush=True)


if __name__ == '__main__':
    main()
