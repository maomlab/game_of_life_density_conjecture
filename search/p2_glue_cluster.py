"""Glue experiment G5 (ROADMAP): do glue costs add up?

On every twisted torus with N cells, for each deficit d = 0..DMAX (at least N - d live cells over
the two phases, i.e. density at least 1/2 - d/2N), the largest number of glue windows of an orbit
with F^2(x) = x.  Windows: the cols x rows pair window at each of the N positions, in both phase
orders (2N windows).  A window is glue if it is not in the allowed set: static windows,
complementary windows, and windows that occur in a density-1/2 orbit on a torus with at most 32
cells (as in p2_genuine_only.py); the glue-free LP has value exactly 1/2.  Each selected glue
indicator excludes every allowed pattern; cardinalities by incremental totalizers.  If a deficit d
allows only about d glue windows, glue costs add up; if it allows many, dense clusters of glue are
cheap and they are the configurations to understand.
With FAKE=1 the windows counted are those equal to a glue pattern of the cheapest fake solution
(logs/p2_vertex_KL.npy) instead of all glue windows; NS=48,50 restricts the tori to those sizes.
usage: [JOBS=10] [NMIN=9] [DMAX=6] [FAKE=1] [NS=..] python3 p2_glue_cluster.py COLS ROWS NMAX
       (run from search/)"""
import os
import sys
import time
from multiprocessing import Pool
import numpy as np
from pysat.card import ITotalizer
from p2avg_lp import setup
from certlib import admissible_patterns
from p2_coboundary import patterns
from p2_glue_torus import torus_solver

k, l, NMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
NMIN = int(os.environ.get('NMIN', '9'))
DMAX = int(os.environ.get('DMAX', '6'))
W, cons, terms = setup(k, l)
half = k * l
mask = (1 << half) - 1
pats = admissible_patterns(W, cons)
G, _ = patterns(k, l, 32)
gen = np.unique((G.astype(np.int64) << np.arange(2 * half, dtype=np.int64)).sum(axis=1))
lo, hi = pats & mask, pats >> half
ALLOWED = pats[(lo == hi) | ((lo ^ hi) == mask) | np.isin(pats, gen)].tolist()
FAKE = bool(int(os.environ.get('FAKE', '0')))
if FAKE:
    _v = np.load(f"logs/p2_vertex_{k}{l}.npy")
    FAKEPATS = _v[_v[:, 2] == 1, 0].tolist()


def cluster(lat):
    """Largest number of glue windows for each deficit d = 0..DMAX (-1: no orbit with that deficit)."""
    a, b, s = lat
    N = a * b
    S, var, X = torus_solver(a, b, s)
    top = len(var)
    g = []
    for j in range(b):
        for i in range(a):
            for tau in (0, 1):
                wv = [X(t + tau, i + wi, j + wj) for (wi, wj, t) in W]
                if FAKE:                  # one indicator per fake glue pattern: it forces the window
                    for p in FAKEPATS:
                        req, ok = {}, True
                        for n, v in enumerate(wv):
                            if req.setdefault(v, (p >> n) & 1) != (p >> n) & 1:
                                ok = False
                                break
                        top += 1
                        g.append(top)
                        if not ok:
                            S.add_clause([-top])
                        for v, bit in req.items():
                            S.add_clause([-top, v if bit else -v])
                    continue
                top += 1
                g.append(top)
                for p in ALLOWED:         # glue indicator -> the window is no allowed pattern
                    req, ok = {}, True
                    for n, v in enumerate(wv):
                        if req.setdefault(v, (p >> n) & 1) != (p >> n) & 1:
                            ok = False
                            break
                    if ok:
                        S.add_clause([-top] + [-v if bit else v for v, bit in req.items()])
    cells = list(var.values())
    dead = ITotalizer(lits=[-v for v in cells], ubound=N + DMAX + 1, top_id=top)
    for cl in dead.cnf.clauses:
        S.add_clause(cl)
    nong = ITotalizer(lits=[-v for v in g], ubound=len(g), top_id=dead.top_id)
    for cl in nong.cnf.clauses:
        S.add_clause(cl)
    out = []
    m = 0
    for d in range(DMAX + 1):
        asm = [-dead.rhs[N + d]]
        if not S.solve(assumptions=asm):
            out.append(-1)
            continue
        while True:
            model = S.get_model()
            m = max(m, sum(1 for v in g if model[v - 1] > 0))
            if m >= len(g) or not S.solve(assumptions=asm + [-nong.rhs[len(g) - m - 1]]):
                break
        out.append(m)
    S.delete()
    return N, lat, out


if __name__ == '__main__':
    t0 = time.time()
    print(f"{k}x{l}: {len(ALLOWED)} allowed of {len(pats)} admissible patterns", flush=True)
    sizes = [int(v) for v in os.environ['NS'].split(',')] if 'NS' in os.environ else range(NMIN, NMAX + 1)
    lat = [(a, n // a, s) for n in sizes for a in range(1, n + 1) if n % a == 0 for s in range(a)]
    best, left = {}, {}
    for L in lat:
        left[L[0] * L[1]] = left.get(L[0] * L[1], 0) + 1
    print("largest number of glue windows (of 2N) for each deficit d (-: no orbit with deficit <= d);"
          " each N is printed when all its tori are done", flush=True)
    with Pool(int(os.environ.get('JOBS', '10'))) as pool:
        for N, L, out in pool.imap_unordered(cluster, lat):
            cur = best.setdefault(N, [(-1, None)] * (DMAX + 1))
            best[N] = [max(c, (o, L)) if o >= 0 else c for c, o in zip(cur, out)]
            left[N] -= 1
            if left[N] == 0:
                row = " ".join(f"d={d}:{'-' if m < 0 else f'{m}/{2 * N}'}" for d, (m, L) in enumerate(best[N]))
                print(f"  N={N}: {row} ({time.time() - t0:.0f}s)", flush=True)
    np.save(f"logs/p2_glue_cluster_{k}{l}{'_fake' if FAKE else ''}.npy", np.array([[N] + [m for m, L in best[N]] for N in sorted(best)]))
