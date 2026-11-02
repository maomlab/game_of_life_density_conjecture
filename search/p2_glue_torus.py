"""Glue experiment G3, on tori: how far below density 1/2 is the densest orbit that contains a glue
pattern?

For each pattern P of the optimal pseudo-measure of maximal support on the cols x rows pair window
(IPM, as in p2_glue_cost.py) and each twisted torus Z^2/<(a,0),(s,b)> with N = ab cells, the deficit
is N minus the largest number of live cells, over both phases, of an orbit with F^2(x) = x that
contains P at the origin (density 1/2 means N live cells over the two phases).  One incremental
solver per torus (P and the bound as assumptions, cardinality by an incremental totalizer).  The
script prints, for each pattern class and each N, the smallest deficit over all tori with N cells.
A deficit that stays bounded as N grows means that a glue pattern is a localized defect of finite
cost; a deficit that grows with N means that it forces a defect across the torus.
usage: [JOBS=10] [NMIN=9] [VERTEX=1 | PATS=file.npy] python3 p2_glue_torus.py COLS ROWS NMAX      (run from search/)"""
import itertools
import os
import sys
import time
from multiprocessing import Pool
import numpy as np
from pysat.solvers import Cadical153
from pysat.card import ITotalizer
from p2avg_lp import setup
from p2_coboundary import patterns
from p2_glue_cost import optimum

k, l, NMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
NMIN = int(os.environ.get('NMIN', '9'))
W, cons, terms = setup(k, l)
RULE = [[int(c == 3 or (a and c == 2)) for c in range(9)] for a in (0, 1)]
DMAX = int(os.environ.get('DMAX', '6'))     # deficits above DMAX are reported as > DMAX
VERTEX = bool(int(os.environ.get('VERTEX', '0')))   # patterns: glue of logs/p2_vertex_KL.npy
PATS = os.environ.get('PATS')            # or the rows (code, weight, glue flag) of this .npy file


def torus_solver(a, b, s, solver=Cadical153):
    """Solver with the clauses of F^2(x) = x on the torus <(a,0),(s,b)>; returns the solver, the
    variable of each cell (t, i, j) of the fundamental domain, and X(t, i, j), the variable of any
    cell of the plane."""
    def cell(i, j):
        q, r = divmod(j, b)
        return (i - q * s) % a, r
    var = {}
    for t in (0, 1):
        for j in range(b):
            for i in range(a):
                var[(t, i, j)] = len(var) + 1
    X = lambda t, i, j: var[(t % 2,) + cell(i, j)]
    S = solver()
    for t in (0, 1):
        for j in range(b):
            for i in range(a):
                ins = [X(t, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)]
                ins.append(X(t, i, j))
                out = X(t + 1, i, j)
                seen = set()
                for bits in itertools.product((0, 1), repeat=9):
                    asg, ok = {}, True
                    for v, bb in zip(ins, bits):
                        if asg.setdefault(v, bb) != bb:
                            ok = False
                            break
                    if not ok:
                        continue
                    o = RULE[bits[8]][sum(bits[:8])]
                    cl = tuple(sorted(set((-v if bb else v) for v, bb in zip(ins, bits))))
                    if out in asg:
                        if asg[out] != o:
                            seen.add(cl)
                    else:
                        seen.add(cl + ((out if o else -out),))
                for cl in seen:
                    S.add_clause(list(cl))
    return S, var, X


def torus(arg, models=False):
    """Smallest deficit of each pattern on the torus <(a,0),(s,b)> (DMAX + 1 if none <= DMAX); with
    models=True also the orbit attaining it, as a (2, b, a) array of the cells (i, j) of a fundamental
    domain in both phases (None if none)."""
    (a, b, s), pats = arg
    S, var, X = torus_solver(a, b, s)
    lits = list(var.values())
    tot = ITotalizer(lits=[-v for v in lits], ubound=a * b + DMAX + 1, top_id=len(var))
    for cl in tot.cnf.clauses:
        S.add_clause(cl)
    out, mods = [], []
    for p in pats:
        fix, ok = {}, True
        for n, (i, j, t) in enumerate(W):
            v, bit = X(t, i, j), (int(p) >> n) & 1
            if fix.setdefault(v, bit) != bit:
                ok = False
                break
        if not ok:                         # the window does not fit consistently on this torus
            out.append(DMAX + 1)
            mods.append(None)
            continue
        asm = [v if bit else -v for v, bit in fix.items()]
        d, mod = DMAX + 1, None
        for dd in range(DMAX + 1):         # at most N + dd dead cells over the 2N cell-phases
            if S.solve(assumptions=asm + [-tot.rhs[a * b + dd]]):
                d = dd
                if models:
                    m = S.get_model()
                    mod = np.array([[[int(m[var[(t, i, j)] - 1] > 0) for i in range(a)] for j in range(b)]
                                    for t in (0, 1)], dtype=np.uint8)
                break
        out.append(d)
        mods.append(mod)
    S.delete()
    return (a * b, np.array(out), mods) if models else (a * b, np.array(out))


if __name__ == '__main__':
    t0 = time.time()
    G, _ = patterns(k, l, 32)
    gen = set((G.astype(np.int64) << np.arange(len(W), dtype=np.int64)).sum(axis=1).tolist())
    if VERTEX or PATS:                     # the glue patterns of the cheapest fake solution, or a file
        Vx = np.load(PATS or f"logs/p2_vertex_{k}{l}.npy")
        P, mu = Vx[Vx[:, 2] == 1, 0], Vx[Vx[:, 2] == 1, 1] / 1e6 / 156
        sup = np.arange(len(P))
    else:
        pats, mu = optimum()
        sup = np.where(mu > 0)[0]
        P = pats[sup]
    genuine = np.array([int(p) in gen for p in P])
    print(f"{k}x{l}: {len(P)} patterns ({genuine.sum()} genuine, {(~genuine).sum()} glue) ({time.time() - t0:.0f}s)",
          flush=True)
    lat = [(a, n // a, s) for n in range(NMIN, NMAX + 1) for a in range(1, n + 1) if n % a == 0 for s in range(a)]
    best = {}
    with Pool(int(os.environ.get('JOBS', '10'))) as pool:
        for n, d in pool.imap_unordered(torus, [(L, P) for L in lat]):
            best[n] = np.minimum(best.get(n, np.full(len(P), DMAX + 1)), d)
    for n in sorted(best):
        row = []
        for name, sel in (('genuine', genuine), ('glue', ~genuine)):
            h = dict(zip(*np.unique(best[n][sel], return_counts=True)))
            row.append(f"{name} " + " ".join(f"{d if d <= DMAX else '>' + str(DMAX)}:{c}" for d, c in sorted(h.items())))
        print(f"  N={n}: " + "; ".join(row), flush=True)
    run = np.full(len(P), DMAX + 1)
    for n in sorted(best):
        run = np.minimum(run, best[n])
    print(f"  smallest deficit over all N <= {NMAX}, glue: "
          f"{dict(zip(*np.unique(run[~genuine], return_counts=True)))} ({time.time() - t0:.0f}s)", flush=True)
    np.save(PATS.replace('.npy', '_torus.npy') if PATS else f"logs/p2_glue_torus_{k}{l}{'_vertex' if VERTEX else ''}.npy", np.stack([P, (mu[sup] * 1e12).astype(np.int64), genuine.astype(np.int64)] +
                                                      [best[n] for n in sorted(best)], axis=1))
