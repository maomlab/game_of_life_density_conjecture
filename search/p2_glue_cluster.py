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
(logs/p2_vertex_KL.npy) instead of all glue windows; NS=48,50 restricts the tori to those sizes,
AS=6 to the tori <(6,0),(s,b)>, TORI=a,b,s;... to the listed tori <(a,0),(s,b)>.
CYL=2,...,6 adds the windows of the density-1/2 cylinder orbits of those widths to the allowed set
(then a glue window at deficit 0 is a genuine window missing from the allowed set).
Each torus gets TLIM seconds; a count found when the time runs out is a lower bound (printed m+).
With KAPPA=50 test the bound deficit >= (glue windows)/50 instead: for each d with 50 d < 2N, is
there an orbit with deficit <= d and more than 50 d glue windows (yes / no / ?, TLIM seconds each)?
With CUBE=1 each KAPPA question is split by the glue pattern of window 0 (one solve per admissible
pattern outside the allowed set, incremental): far faster than one solve on large tori.
usage: [JOBS=10] [NMIN=9] [DMIN=0] [DMAX=6] [FAKE=1] [CYL=..] [EXTRA=..] [NS=..] [AS=..] [TORI=..] [TLIM=..] [KAPPA=.. [CUBE=1]] python3 p2_glue_cluster.py COLS ROWS NMAX
       (run from search/)"""
import os
import sys
import time
from multiprocessing import Pool
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Cadical195
from p2avg_lp import setup
from certlib import admissible_patterns
from p2_coboundary import patterns
from p2_glue_torus import torus_solver

k, l, NMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
NMIN = int(os.environ.get('NMIN', '9'))
DMAX = int(os.environ.get('DMAX', '6'))
DMIN = int(os.environ.get('DMIN', '0'))           # KAPPA: skip the questions d < DMIN
TLIM = float(os.environ.get('TLIM', '1e9'))       # seconds per torus
KAPPA = int(os.environ.get('KAPPA', '0'))
CUBE = bool(int(os.environ.get('CUBE', '0')))
W, cons, terms = setup(k, l)
half = k * l
mask = (1 << half) - 1
pats = admissible_patterns(W, cons)
G, _ = patterns(k, l, 32)
if os.environ.get('CYL'):                 # also the windows of the density-1/2 cylinder orbits
    from p2_critical import cyl_patterns
    G = np.unique(np.concatenate([G, cyl_patterns(k, l, [int(v) for v in os.environ['CYL'].split(',')])]), axis=0)
gen = np.unique((G.astype(np.int64) << np.arange(2 * half, dtype=np.int64)).sum(axis=1))
if os.environ.get('EXTRA'):              # more genuine codes (p2_genuine_closure.py)
    gen = np.union1d(gen, np.load(os.environ['EXTRA']))
lo, hi = pats & mask, pats >> half
ALLOWED = pats[(lo == hi) | ((lo ^ hi) == mask) | np.isin(pats, gen)].tolist()
GLUE = pats[~((lo == hi) | ((lo ^ hi) == mask) | np.isin(pats, gen))].tolist()
FAKE = bool(int(os.environ.get('FAKE', '0')))
if FAKE:
    _v = np.load(f"logs/p2_vertex_{k}{l}.npy")
    FAKEPATS = _v[_v[:, 2] == 1, 0].tolist()


def cluster(lat):
    """Per deficit d = 0..DMAX: the largest number of counted windows of an orbit with deficit <= d
    (0 if no such orbit has one) and whether it is exact."""
    a, b, s = lat
    N = a * b
    S, var, X = torus_solver(a, b, s, Cadical195)
    top = len(var)
    g, wins = [], []
    for j in range(b):
        for i in range(a):
            for tau in (0, 1):
                wv = [X(t + tau, i + wi, j + wj) for (wi, wj, t) in W]
                wins.append(wv)
                if FAKE:                  # window indicator -> one of the fake patterns (one indicator each)
                    top += 1
                    y = top
                    g.append(y)
                    alts = []
                    for p in FAKEPATS:
                        req, ok = {}, True
                        for n, v in enumerate(wv):
                            if req.setdefault(v, (p >> n) & 1) != (p >> n) & 1:
                                ok = False
                                break
                        if not ok:
                            continue
                        top += 1
                        alts.append(top)
                        for v, bit in req.items():
                            S.add_clause([-top, v if bit else -v])
                    S.add_clause([-y] + alts)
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
    deadline = time.time() + TLIM

    def solve(asm):                       # True / False, or None when the time budget runs out
        while time.time() < deadline:     # CaDiCaL cannot be interrupted: chunks of conflicts
            S.conf_budget(50000)
            r = S.solve_limited(assumptions=asm)
            if r is not None:
                return r
        return None

    count = lambda model: sum(1 for v in g if model[v - 1] > 0)
    # translations and the time shift act transitively on the 2N windows and keep the deficit, so an
    # orbit with a counted window may be assumed to have one at window 0; this anchors every query
    # (plain existence at deficit <= d, i.e. the largest density on the torus, is much harder)
    if KAPPA:                             # per d with KAPPA d < 2N: an orbit with > KAPPA d glue windows?
        cubes = [[]]
        if CUBE:                          # window 0 is glue iff it is one of the glue patterns
            cubes = []
            for p in GLUE:
                req, ok = {}, True
                for n, v in enumerate(wins[0]):
                    if req.setdefault(v, (p >> n) & 1) != (p >> n) & 1:
                        ok = False
                        break
                if ok:
                    cubes.append([v if bit else -v for v, bit in req.items()])
        out = []
        for d in range(DMIN, DMAX + 1):
            if KAPPA * d >= len(g):
                break
            deadline = time.time() + TLIM
            r = False
            for c in cubes:
                r = solve([-dead.rhs[N + d], g[0], -nong.rhs[len(g) - KAPPA * d - 1]] + c)
                if r is not False:
                    break
            out.append((d, r))
        S.delete()
        return N, lat, out
    out = []                              # per d: (m, exact); m = 0: no orbit with a counted window
    m = 0
    for d in range(DMAX + 1):
        asm = [-dead.rhs[N + d], g[0]]
        r = False
        while m < len(g):
            r = solve(asm + [-nong.rhs[len(g) - m - 1]])
            if r is not True:
                break
            m = max(m, count(S.get_model()))
        out.append((m, r is False))
    S.delete()
    return N, lat, out


if __name__ == '__main__':
    t0 = time.time()
    print(f"{k}x{l}: {len(ALLOWED)} allowed of {len(pats)} admissible patterns", flush=True)
    sizes = [int(v) for v in os.environ['NS'].split(',')] if 'NS' in os.environ else range(NMIN, NMAX + 1)
    AS = [int(v) for v in os.environ['AS'].split(',')] if 'AS' in os.environ else None
    lat = [(a, n // a, s) for n in sizes for a in range(1, n + 1) if n % a == 0 and (AS is None or a in AS)
           for s in range(a)]
    if 'TORI' in os.environ:
        lat = [tuple(int(v) for v in t.split(',')) for t in os.environ['TORI'].split(';')]
    best, left = {}, {}
    for L in lat:
        left[L[0] * L[1]] = left.get(L[0] * L[1], 0) + 1
    print("largest number of counted windows (of 2N) in an orbit with deficit <= d (m+: lower bound,"
          " time out); each torus is printed as it finishes, each N when all its tori are", flush=True)
    fmt = lambda m, ex: f"{m}{'' if ex else '+'}"
    if KAPPA:
        print(f"an orbit with deficit <= d and more than {KAPPA} d glue windows? (yes / no / ?: time out)", flush=True)
        word = {True: 'yes', False: 'no', None: '?'}
        with Pool(int(os.environ.get('JOBS', '10'))) as pool:
            for N, L, out in pool.imap_unordered(cluster, lat):
                print(f"    N={N} <({L[0]},0),({L[2]},{L[1]})>: " + " ".join(f"d={d}:{word[r]}" for d, r in out)
                      + f" ({time.time() - t0:.0f}s)", flush=True)
        sys.exit()
    with Pool(int(os.environ.get('JOBS', '10'))) as pool:
        for N, L, out in pool.imap_unordered(cluster, lat):
            print(f"    N={N} <({L[0]},0),({L[2]},{L[1]})>: " + " ".join(fmt(m, ex) for m, ex in out)
                  + f" ({time.time() - t0:.0f}s)", flush=True)
            # per d: largest m, whether it is exact (every torus decided), and a torus attaining it
            cur = best.setdefault(N, [(0, True, None)] * (DMAX + 1))
            best[N] = [(max(c[0], m), c[1] and ex, L if m > c[0] else c[2]) for c, (m, ex) in zip(cur, out)]
            left[N] -= 1
            if left[N] == 0:
                row = " ".join(f"d={d}:{fmt(m, ex)}" for d, (m, ex, L) in enumerate(best[N]))
                print(f"  N={N} (of {2 * N} windows): {row} ({time.time() - t0:.0f}s)", flush=True)
    np.save(f"logs/p2_glue_cluster_{k}{l}{'_fake' if FAKE else ''}.npy",
            np.array([[N] + [m for m, ex, L in best[N]] + [ex for m, ex, L in best[N]] for N in sorted(best)]))
