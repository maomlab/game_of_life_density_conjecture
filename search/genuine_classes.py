"""B.2 / B.13 (2026-12-13): which window classes occur in genuine doubly periodic period-2 configurations.

Every class of a doubly periodic period-2 configuration lies in the final iterated core W* of the
admissible windows, at every depth: its row-pair words are periodic, so the (deterministic) skeleton
runs on them enter cycles that read every window of the word, and local soundness keeps them alive
(induction over the rounds).  So the classes found here are a lower bound for W*, independent of units
`110` and `121`.

For each torus lattice (R rows, C columns, shear s: cell (r + R, c) = (r, c - s)), one incremental SAT
solver holds the period-2 rule; for every class not yet seen, the solver is asked for a configuration
whose window at the origin is that class's representative code (18 unit assumptions), with a conflict
budget.  A solution marks every class it contains.

usage: python3 search/genuine_classes.py OUT.json RxC[sS] [RxC[sS] ...]   (BUDGET=conflicts per query)"""
import json
import os
import sys
import time

import numpy as np
from pysat.formula import IDPool
from pysat.solvers import Glucose4

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402

BUDGET = int(os.environ.get('BUDGET', '20000'))


def lattice_solver(R, C, shear):
    pool = IDPool()

    def cell(r, c):
        q, r0 = divmod(r, R)
        return r0, (c - q * shear) % C
    x = {(r, c, t): pool.id(('x', r, c, t)) for r in range(R) for c in range(C) for t in (0, 1)}
    X = lambda r, c, t: x[cell(r, c) + (t,)]   # noqa: E731
    s = Glucose4()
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
                    s.add_clause(lits)
    # the window at the origin: bit (i, j, t) is the cell at column offset i, row offset j
    origin = [(pairwin.bit_index(i, j, t), X(j, i, t)) for (i, j, t) in pairwin.PAIR]
    return s, x, origin, cell


def config_classes(R, C, shear, x, mdl, can):
    A = np.array([[int(x[(r, c, 0)] in mdl) for c in range(C)] for r in range(R)])
    B = np.array([[int(x[(r, c, 1)] in mdl) for c in range(C)] for r in range(R)])
    if shear:
        # unroll the sheared lattice to an ordinary torus of R * C / g rows ... simpler: read windows directly
        codes = set()
        for r in range(R):
            for c in range(C):
                code = 0
                for (i, j, t) in pairwin.PAIR:
                    q, r0 = divmod(r + j, R)
                    G = A if t == 0 else B
                    if G[r0][(c + i - q * shear) % C]:
                        code |= 1 << pairwin.bit_index(i, j, t)
                codes.add(code)
        return {int(can[c]) for c in codes}
    return {int(c) for c in np.unique(can[pairwin.window_codes(A, B)])}


def main(out, *lats):
    can = pairwin.canon_table()
    adm = pairwin.admissible_table()
    reps = [int(c) for c in pairwin.classes(adm)]
    seen = {}
    if os.path.exists(out):
        seen = {int(k): v for k, v in json.load(open(out))['seen'].items()}
        print(f'resuming: {len(seen)} classes seen', flush=True)
    t00 = time.time()
    for lat in lats:
        R, rest = lat.split('x')
        C, shear = (rest.split('s') + ['0'])[:2]
        R, C, shear = int(R), int(C), int(shear)
        t0 = time.time()
        s, x, origin, _ = lattice_solver(R, C, shear)
        nsat = nuns = nunk = 0
        for rep in reps:
            if rep in seen:
                continue
            assum = [(v if (rep >> b) & 1 else -v) for b, v in origin]
            s.conf_budget(BUDGET)
            res = s.solve_limited(assumptions=assum)
            if res is None:
                nunk += 1
            elif res:
                nsat += 1
                mdl = set(v for v in s.get_model() if v > 0)
                for c in config_classes(R, C, shear, x, mdl, can):
                    seen.setdefault(c, lat)
            else:
                nuns += 1
        s.delete()
        print(f'{lat}: {nsat} SAT queries, {nuns} UNSAT, {nunk} unknown; {len(seen)}/{len(reps)} classes seen '
              f'({time.time() - t0:.0f}s, total {time.time() - t00:.0f}s)', flush=True)
        json.dump({'note': 'classes of genuine doubly periodic period-2 configurations (search/genuine_classes.py): '
                           'a lower bound for the final core W*',
                   'n_admissible_classes': len(reps), 'seen': {str(k): v for k, v in sorted(seen.items())}},
                  open(out, 'w'))


if __name__ == '__main__':
    main(*sys.argv[1:])
