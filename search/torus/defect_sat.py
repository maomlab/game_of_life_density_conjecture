"""Localized periodic defects in a density-1/2 background agar.
A defect = a p-periodic orbit equal to the background A outside an M x M region R.
If sum_{t, R} y > sum_{t, R} A (positive excess), copies placed far apart on a sublattice of A's
periods give an oscillator of density > 1/2 (a counterexample).  We ask SAT for excess >= 1.
usage: defect_sat.py background M p [timeout]"""
import sys, itertools, time, threading
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

import os
EXTRA = os.environ.get('EXTRA')
BG = {
    # name: (function (t,i,j) -> 0/1, time period)
    'stripes':   (lambda t, i, j: int(j % 2 == 0), 1),
    'thick':     (lambda t, i, j: int((j + 2 * t) % 4 in (0, 1)), 2),
    'empty':     (lambda t, i, j: 0, 1),
    'diag':      (lambda t, i, j: int((i + j) % 4 in (0, 1)) if False else int(((i + j) // 2 + j) % 2 == 0), 1),
}

def life(alive, k):
    return (k == 3) or (alive and k == 2)

def run(bgname, M, p, tl=600, extra=1):
    extra = int(EXTRA) if EXTRA is not None else extra
    A, pA = BG[bgname]
    assert p % pA == 0
    pool = IDPool()
    inR = lambda i, j: 0 <= i < M and 0 <= j < M
    def lit(t, i, j):
        t %= p
        if inR(i, j):
            return pool.id(('y', t, i, j))
        return A(t, i, j)          # constant 0/1
    clauses = []
    for t in range(p):
        for i in range(-1, M + 1):
            for j in range(-1, M + 1):
                ins = [lit(t, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1)]
                out = lit(t + 1, i, j)
                # variable inputs = neighbourhood cells inside R (k = 3*(di+1) + (dj+1))
                vk = [k for k in range(9) if inR(i + (k // 3) - 1, j + (k % 3) - 1)]
                if not vk and not inR(i, j):
                    continue
                for bits in itertools.product((0, 1), repeat=len(vk)):
                    vals = [None] * 9
                    for k in range(9):
                        if k in vk:
                            vals[k] = bits[vk.index(k)]
                        else:
                            vals[k] = ins[k]
                    cnt = sum(vals) - vals[4]
                    o = life(vals[4], cnt)
                    cl = [(-ins[k] if bits[vk.index(k)] else ins[k]) for k in vk]
                    if inR(i, j):
                        clauses.append(cl + [out if o else -out])
                    else:
                        if int(o) != out:
                            clauses.append(cl)   # forbidden: background cell would change
    ys = [pool.id(('y', t, i, j)) for t in range(p) for i in range(M) for j in range(M)]
    base = sum(A(t, i, j) for t in range(p) for i in range(M) for j in range(M))
    card = CardEnc.atleast(lits=ys, bound=base + extra, vpool=pool, encoding=EncType.seqcounter)
    t0 = time.time()
    with Cadical153(bootstrap_with=clauses + card.clauses) as s:
        timer = threading.Timer(tl, s.interrupt); timer.start()
        res = s.solve_limited(expect_interrupt=True)
        timer.cancel()
        if res is None:
            return 'timeout', time.time() - t0, None
        if res:
            model = set(l for l in s.get_model() if l > 0)
            grid = [[[1 if pool.id(('y', t, i, j)) in model else 0 for i in range(M)] for j in range(M)] for t in range(p)]
            return 'SAT', time.time() - t0, grid
        return 'UNSAT', time.time() - t0, None

if __name__ == "__main__":
    bg = sys.argv[1]; M = int(sys.argv[2]); p = int(sys.argv[3])
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    res, dt, grid = run(bg, M, p, tl)
    print(f"background={bg} M={M} p={p}: {res} ({dt:.1f}s)", flush=True)
    if grid:
        for t, g in enumerate(grid):
            print(f"t={t}")
            for row in g:
                print(''.join('#' if c else '.' for c in row))
