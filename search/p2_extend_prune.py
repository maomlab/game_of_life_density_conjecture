"""Glue experiment G2 (ROADMAP): remove from the period-2 LP the window patterns that occur in no
period-2 history, a valid strengthening of the relaxation.

A pattern of the cols x rows pair window *extends to radius r* if the window, enlarged by r cells on
every side, has an assignment of both phases that agrees with the pattern and obeys
F(phase 0) = phase 1 and F(phase 1) = phase 0 at every cell whose 3 x 3 neighbourhood lies in the
enlarged box (SAT, one incremental solver per box, the pattern as assumptions).  Every pattern
of a real period-2 orbit extends to every radius, so the LP restricted to the patterns that extend to
radius r is still an upper bound for the density of period-2 oscillators.  For each r the script
prints how many patterns survive and the restricted LP value (HiGHS IPM).
usage: [JOBS=10] python3 p2_extend_prune.py COLS ROWS RMAX      (run from search/)"""
import itertools
import os
import sys
import time
from multiprocessing import Pool
import numpy as np
import highspy
import scipy.sparse as sp
from pysat.solvers import Cadical153
from p2avg_lp import setup
from certlib import admissible_patterns, keys

k, l, RMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
W, cons, terms = setup(k, l)
oi, oj = k // 2, l // 2
RULE = [[int(c == 3 or (a and c == 2)) for c in range(9)] for a in (0, 1)]


def box_solver(r):
    """CNF of a period-2 history on the window enlarged by r; returns the solver and the variable of
    each window cell (in the order of W)."""
    xs = range(-oi - r, k - oi + r)
    ys = range(-oj - r, l - oj + r)
    var = {(i, j, t): n + 1 for n, (i, j, t) in enumerate(itertools.product(xs, ys, (0, 1)))}
    S = Cadical153()
    for i in xs[1:-1]:
        for j in ys[1:-1]:
            for t in (0, 1):
                nb = [var[(i + di, j + dj, t)] for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)]
                c, out = var[(i, j, t)], var[(i, j, 1 - t)]
                for bits in itertools.product((0, 1), repeat=9):
                    lits = [-v if b else v for v, b in zip(nb + [c], bits)]
                    o = RULE[bits[8]][sum(bits[:8])]
                    S.add_clause(lits + [out if o else -out])
    return S, [var[q] for q in W]


def work(arg):
    r, chunk = arg
    S, wv = box_solver(r)
    ok = []
    for p in chunk:
        ok.append(S.solve(assumptions=[v if (p >> n) & 1 else -v for n, v in enumerate(wv)]))
    S.delete()
    return np.array(ok, dtype=bool)


def lp(P):
    N = len(P)
    idx = {q: i for i, q in enumerate(W)}
    v = 0.5 * (((P >> idx[(0, 0, 0)]) & 1) + ((P >> idx[(0, 0, 1)]) & 1)).astype(float)
    offs, nv = [], 1
    for d, pts in terms: offs.append(nv); nv += 1 << len(pts)
    rr = np.arange(N); rows = [rr]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [rr, rr]; cols += [o + keys(P, W, pts, d), o + keys(P, W, pts, (0, 0, 0))]; vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv)); A.sum_duplicates()
    h = highspy.Highs(); h.setOptionValue("output_flag", False); h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf; L = highspy.HighsLp(); L.num_col_ = nv; L.num_row_ = N
    c = np.zeros(nv); c[0] = 1; lo = np.full(nv, -30.0); hi = np.full(nv, 30.0); lo[0] = -inf; hi[0] = inf
    L.col_cost_ = c; L.col_lower_ = lo; L.col_upper_ = hi; L.row_lower_ = np.full(N, -inf); L.row_upper_ = -v
    L.a_matrix_.format_ = highspy.MatrixFormat.kColwise; L.a_matrix_.start_ = A.indptr.astype(np.int32)
    L.a_matrix_.index_ = A.indices.astype(np.int32); L.a_matrix_.value_ = A.data
    h.passModel(L); h.run()
    return h.getSolution().col_value[0]


if __name__ == '__main__':
    t0 = time.time()
    pats = admissible_patterns(W, cons)
    print(f"{k}x{l}: {len(pats)} admissible patterns, LP {lp(pats):.6f} ({time.time() - t0:.0f}s)", flush=True)
    jobs = int(os.environ.get('JOBS', '10'))
    with Pool(jobs) as P:
        for r in range(1, RMAX + 1):
            chunks = np.array_split(pats, 4 * jobs)
            pats = pats[np.concatenate(P.map(work, [(r, c) for c in chunks]))]
            print(f"  radius {r} (box {k + 2 * r}x{l + 2 * r}): {len(pats)} patterns extend, "
                  f"LP {lp(pats):.6f} ({time.time() - t0:.0f}s)", flush=True)
            np.save(f"logs/p2_extend_{k}{l}_r{r}.npy", pats)
