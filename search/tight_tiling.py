"""Do the tight patterns of a certificate tile?  (roadmap B3 / D)

A configuration all of whose windows are tight patterns of a certificate h (val + delta h = c
exactly) has average density exactly c, by telescoping.  For the period-2 certificate on the 3 x 3
block (value 16/31 > 1/2):
  * a periodic tiling by tight patterns would be a counterexample to the conjecture;
  * a tiling of the plane that exists only aperiodically would give c* > 1/2;
  * if no large box can be tiled, the excess of the LP is a local artefact that larger windows
    must remove.
This script computes the exact certificate (st_window with S = (0, 0, 2), wrapping transfers,
exact_lp.py), extracts the tight patterns T, and asks a SAT solver for the largest n such that
an n x n box (open boundary) in two phases has every 3 x 3 window in T; then for tori.
usage: python3 tight_tiling.py nmax [w h c]   (default 3 3 16/31)"""
import sys
import time
import pickle
from fractions import Fraction as F
import numpy as np
import certlib
from certlib import keys
from exact_lp import exact_cert
from st_twist import st_window, rep
from gcert_export import admissible
from pysat.solvers import Cadical153

S = (0, 0, 2)


def tight_patterns(w=3, h=3, cstar=F(16, 31)):
    certlib.NORM = lambda q: rep(q, S)
    W, cons, terms = st_window(S, w, h)
    # time-averaged objective P(0,0,0) + P(0,0,1) against 2c, spatial transfers only (for period 2
    # this has the same value as the wrapping time transfer, whose table has 2^|W| entries)
    terms = [(d, pts) for d, pts in terms if d != (0, 0, 1)]
    pats = admissible(W, cons)
    idx = {q: n for n, q in enumerate(W)}
    live = (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.int64)
    cstar = 2 * cstar
    out = f"logs/p2_{w}{h}_exact.pkl"
    ok = exact_cert(W, cons, terms, cstar, tol=1e-6, DEN=10 ** 6, out=out, pats=pats, val=live)
    assert ok
    d = pickle.load(open(out, "rb"))
    hx, L, offs = d["h"], d["L"], d["offs"]
    D = L * cstar.denominator
    C = cstar.numerator * L
    tot = D * live
    for (dd, pts), o in zip(terms, offs):
        tb = np.array([int(hx[o + kk - 1] * D) for kk in range(1 << len(pts))], dtype=np.int64)
        tot = tot + tb[keys(pats, W, pts, dd)] - tb[keys(pats, W, pts, (0, 0, 0))]
    assert tot.max() <= C
    T = pats[tot == C]
    return W, T, (w, h)


def tile(W, T, n, torus=False, shape=(3, 3)):
    """SAT: n x n box, two phases, every 3 x 3 window (wrapping if torus) has a pattern in T."""
    cell = {}
    for i in range(n):
        for j in range(n):
            for t in (0, 1):
                cell[(i, j, t)] = len(cell) + 1
    v = lambda i, j, t: cell[(i % n, j % n, t)]
    clauses, nv = [], len(cell)
    xs = range(-((shape[0] - 1) // 2), shape[0] // 2 + 1)
    ys = range(-((shape[1] - 1) // 2), shape[1] // 2 + 1)
    sa = range(n) if torus else range(n - shape[0] + 1)
    sb = range(n) if torus else range(n - shape[1] + 1)
    for a in sa:
        for b in sb:
            sel = list(range(nv + 1, nv + 1 + len(T)))
            nv += len(T)
            clauses.append(sel)
            for s, P in zip(sel, T):
                for m, (i, j, t) in enumerate(W):
                    lit = v(a + i - xs[0], b + j - ys[0], t)
                    clauses.append([-s, lit if (P >> m) & 1 else -lit])
    with Cadical153(bootstrap_with=clauses) as s:
        sat = s.solve()
        model = s.get_model() if sat else None
    dens = None
    if sat and torus:
        live = sum(1 for k, x in cell.items() if model[x - 1] > 0)
        dens = F(live, len(cell))
    return sat, dens


if __name__ == "__main__":
    nmax = int(sys.argv[1])
    w, h = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (3, 3)
    cstar = F(sys.argv[4]) if len(sys.argv) > 4 else F(16, 31)
    t0 = time.time()
    W, T, shape = tight_patterns(w, h, cstar)
    print(f"tight patterns: {len(T)} ({time.time() - t0:.0f}s)", flush=True)
    for n in range(3, nmax + 1):
        sat, _ = tile(W, T, n, shape=shape)
        print(f"  open {n}x{n}: {'tileable' if sat else 'NOT tileable'} ({time.time() - t0:.0f}s)",
              flush=True)
        if not sat:
            break
    for n in range(2, min(nmax, 12) + 1):
        sat, dens = tile(W, T, n, torus=True, shape=shape)
        print(f"  torus {n}x{n}: {'tileable, density ' + str(dens) if sat else 'no'} "
              f"({time.time() - t0:.0f}s)", flush=True)
