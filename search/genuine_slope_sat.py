"""O.1 of [SG] (2026-12-24): the best genuine defect slope.  Over period-2 configurations on an R x C torus (with
shear), the largest ratio (sum chi) / #(windows outside T), T = G+ (the 134 ground-state classes and 09d4e; 135).
sum chi = #S - #D = (live cells of both generations) - R C, so density 1/2 is sum chi = 0.

A strict Peierls inequality with constant beta for T needs every ratio <= -beta; the LP's defect slope can never fall
below the best genuine ratio.  Known before: -2/40 = -0.05 (6 x 8).  A configuration with sum chi >= 0 and an outside window
means that T is not the whole ground state (= 0) or that the conjecture is false (> 0).

Queries per torus, for s = 0, 1, 2, ...: is there a configuration with sum chi >= -s and at least floor(s / BEST) + 1
outside windows (s = 0: at least one)?  SAT improves BEST (the torus's configuration is re-checked cell by cell) and the
query is repeated; UNSAT closes s.  s runs to SMAX with floor(s / BEST) + 1 <= R C.

usage: [BEST=0.05] [TLIM=600] [SMAX=8] [CLASSES=T.json] python3 search/genuine_slope_sat.py RxC[xSHEAR] ... (one line of
JSON per query on stdout)"""
import json
import os
import sys
import time
from threading import Timer

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153, Glucose4  # noqa: F401

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
CAN = pairwin.canon_table()
ADM = pairwin.admissible_table()


def base_cnf(R, C, shear, Tcodes):
    pool = IDPool()

    def cell(r, c):
        q, r0 = divmod(r, R)
        return r0, (c - q * shear) % C
    x = {(r, c, t): pool.id(('x', r, c, t)) for r in range(R) for c in range(C) for t in (0, 1)}
    X = lambda r, c, t: x[cell(r, c) + (t,)]   # noqa: E731
    cl, outs = [], []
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
            o = pool.id(('o', r, c))
            outs.append(o)
            bl = [(pairwin.bit_index(i, j, t), X(r + j, c + i, t)) for (i, j, t) in pairwin.PAIR]
            for code in Tcodes:                      # o -> the window here is not in T
                cl.append([-o] + [(-v if (code >> b) & 1 else v) for b, v in bl])
    return pool, x, cl, outs


def check(R, C, shear, conf, Tset):
    """From scratch: Conway's rule both ways, sum chi, outside windows."""
    def at(r, c, t):
        q, r0 = divmod(r, R)
        return conf[t][r0][(c - q * shear) % C]
    for t in (0, 1):
        for r in range(R):
            for c in range(C):
                m = sum(at(r + dr, c + dc, t) for dr in (-1, 0, 1) for dc in (-1, 0, 1) if dr or dc)
                assert at(r, c, 1 - t) == int(m == 3 or (at(r, c, t) and m == 2))
    tot = sum(map(sum, conf[0])) + sum(map(sum, conf[1])) - R * C
    out, cls = 0, set()
    for r in range(R):
        for c in range(C):
            code = 0
            for (i, j, t) in pairwin.PAIR:
                code |= at(r + j, c + i, t) << pairwin.bit_index(i, j, t)
            assert ADM[code]
            if int(CAN[code]) not in Tset:
                out += 1
                cls.add(f'{int(CAN[code]):05x}')
    return tot, out, sorted(cls)


def main():
    best = float(os.environ.get('BEST', '0.05'))
    tlim, smax = float(os.environ.get('TLIM', '600')), int(os.environ.get('SMAX', '8'))
    f = os.environ.get('CLASSES', os.path.join(ROOT, 'hpc/units/data/Gplus_135_classes.json'))
    Tset = {int(CAN[int(c)]) for c in json.load(open(f))}
    Tcodes = [int(c) for c in np.flatnonzero(np.isin(CAN, list(Tset)) & ADM)]
    for spec in sys.argv[1:]:
        p = [int(v) for v in spec.split('x')]
        R, C, shear = p[0], p[1], p[2] if len(p) > 2 else 0
        pool, x, cl, outs = base_cnf(R, C, shear, Tcodes)
        live = [x[r, c, t] for r in range(R) for c in range(C) for t in (0, 1)]
        s = 0
        while s <= smax:
            m = int(np.floor(s / best + 1e-9)) + 1
            if m > R * C:
                break
            c1 = CardEnc.atleast(live, R * C - s, vpool=pool, encoding=EncType.totalizer).clauses
            c2 = [outs] if m == 1 else CardEnc.atleast(outs, m, vpool=pool, encoding=EncType.totalizer).clauses
            t0 = time.time()
            with Cadical153(bootstrap_with=cl + c1 + c2) if tlim <= 0 else Glucose4(bootstrap_with=cl + c1 + c2) as sv:
                if tlim > 0:
                    tm = Timer(tlim, sv.interrupt)
                    tm.start()
                    ok = sv.solve_limited(expect_interrupt=True)
                    tm.cancel()
                else:
                    ok = sv.solve()
                rec = dict(torus=spec, s=s, m=m, sat=ok, seconds=round(time.time() - t0, 1))
                if ok:
                    mod = set(v for v in sv.get_model() if v > 0)
                    conf = [[[int(x[r, c, t] in mod) for c in range(C)] for r in range(R)] for t in (0, 1)]
                    tot, out, cls = check(R, C, shear, conf, Tset)
                    rec.update(chi=tot, outside=out, ratio=tot / out, classes=cls, conf=conf)
            print(json.dumps(rec), flush=True)
            if ok and rec['chi'] < 0 and -rec['chi'] / rec['outside'] < best - 1e-12:
                best = -rec['chi'] / rec['outside']      # a better genuine slope: ask again at this s
                continue
            if ok and rec['chi'] >= 0:
                break                                    # zero cost: T is not the whole ground state
            s += 1


if __name__ == '__main__':
    main()
