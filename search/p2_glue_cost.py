"""Glue experiment G3 (ROADMAP): what does a pattern cost in a real period-2 history?

Box of radius r: the cols x rows pair window enlarged by r cells on every side; the period-2 rule
(F(phase 0) = phase 1, F(phase 1) = phase 0) is imposed at every cell whose 3 x 3 neighbourhood lies
in the box (the core), and the objective is the number of live core cells, both phases.  For a
pattern P fixed on the central window, D_r(P) is the largest objective (iterative SAT with an
incremental totalizer), and the cost is D_r(free) - D_r(P) in cells.  A cost that stays bounded as r
grows means that P is a localized defect; a cost that grows with r means that P forces a defect that
runs to the boundary of the box.  The patterns are those of the optimal pseudo-measure of maximal
support (IPM, as in p2_genuine_mass.py), split into genuine ones (in a density-1/2 orbit on a torus
with at most 32 cells) and glue.
usage: [JOBS=10] python3 p2_glue_cost.py COLS ROWS RMAX      (run from search/)"""
import itertools
import os
import sys
import time
from multiprocessing import Pool
import numpy as np
import highspy
from pysat.solvers import Cadical153
from pysat.card import ITotalizer
from p2avg_lp import setup, solve
from p2_coboundary import patterns

k, l, RMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
W, cons, terms = setup(k, l)
oi, oj = k // 2, l // 2
RULE = [[int(c == 3 or (a and c == 2)) for c in range(9)] for a in (0, 1)]


def best(arg):
    """Largest number of live core cells in the box of radius r with pattern p (None: free)."""
    r, p = arg
    xs = range(-oi - r, k - oi + r)
    ys = range(-oj - r, l - oj + r)
    var = {(i, j, t): n + 1 for n, (i, j, t) in enumerate(itertools.product(xs, ys, (0, 1)))}
    S = Cadical153()
    core = []
    for i in xs[1:-1]:
        for j in ys[1:-1]:
            for t in (0, 1):
                core.append(var[(i, j, t)])
                nb = [var[(i + di, j + dj, t)] for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)]
                c, out = var[(i, j, t)], var[(i, j, 1 - t)]
                for bits in itertools.product((0, 1), repeat=9):
                    lits = [-v if b else v for v, b in zip(nb + [c], bits)]
                    S.add_clause(lits + [out if RULE[bits[8]][sum(bits[:8])] else -out])
    tot = ITotalizer(lits=[-v for v in core], ubound=len(core), top_id=len(var))
    for cl in tot.cnf.clauses:
        S.add_clause(cl)
    fix = [] if p is None else [var[q] if (p >> n) & 1 else -var[q] for n, q in enumerate(W)]
    assert S.solve(assumptions=fix)
    dead = sum(1 for v in core if S.get_model()[v - 1] < 0)
    while dead > 0 and S.solve(assumptions=fix + [-tot.rhs[dead - 1]]):
        dead = sum(1 for v in core if S.get_model()[v - 1] < 0)
    S.delete()
    return len(core) - dead


def optimum():
    x, pats, offs, A, val = solve(W, cons, terms)
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = A.shape[1]; lp.num_row_ = A.shape[0]
    cost = np.zeros(A.shape[1]); cost[0] = 1
    lo = np.full(A.shape[1], -30.0); hi = np.full(A.shape[1], 30.0); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(A.shape[0], -inf); lp.row_upper_ = -val
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    mu = -np.array(h.getSolution().row_dual)
    mu[mu < 1e-9] = 0
    return pats, mu / mu.sum()


if __name__ == '__main__':
    t0 = time.time()
    pats, mu = optimum()
    G, _ = patterns(k, l, 32)
    gen = set((G.astype(np.int64) << np.arange(len(W), dtype=np.int64)).sum(axis=1).tolist())
    sup = np.where(mu > 0)[0]
    genuine = np.array([int(pats[i]) in gen for i in sup])
    print(f"{k}x{l}: support {len(sup)} patterns ({genuine.sum()} genuine, mass {mu[sup][genuine].sum():.3f}) "
          f"({time.time() - t0:.0f}s)", flush=True)
    with Pool(int(os.environ.get('JOBS', '10'))) as P:
        for r in range(1, RMAX + 1):
            free = best((r, None))
            cost = np.array(P.map(best, [(r, int(pats[i])) for i in sup]))
            cost = free - cost
            core = 2 * (k + 2 * r - 2) * (l + 2 * r - 2)
            out = []
            for name, sel in (('genuine', genuine), ('glue', ~genuine)):
                w = mu[sup][sel] / mu[sup][sel].sum()
                cs = cost[sel]
                out.append(f"{name}: mean {np.dot(w, cs):.2f}, min {cs.min()}, max {cs.max()}, "
                           f"histogram {dict(zip(*np.unique(cs, return_counts=True)))}")
            print(f"  r={r} (core {core} cells, free optimum {free} = {free / core:.4f}): " + "; ".join(out)
                  + f" ({time.time() - t0:.0f}s)", flush=True)
            np.save(f"logs/p2_glue_cost_{k}{l}_r{r}.npy", np.stack([pats[sup], (mu[sup] * 1e12).astype(np.int64),
                                                                   genuine.astype(np.int64), cost], axis=1))
