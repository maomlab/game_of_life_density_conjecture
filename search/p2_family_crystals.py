"""Cheap glue in larger translation families, by SAT on their periodic histories.

A period-2 history of the family (a, b) with period P along d = b i - a j is an orbit on the torus of
P cells whose lattice is {u : b u_x - a u_y = 0 mod P} (it contains (a, b)).  Per family and P, for
d = 1..DMAX: the largest number m of glue windows (of 2P) in such an orbit with deficit <= d
(anchored at window 0, as in p2_glue_cluster.py; m+: lower bound, time out).  Each m gives
kappa* <= d/m for the family; families too large for the exact de Bruijn computation
(p2_kappa_family_cert.py, |a| + |b| <= 7) are probed this way.  Same closed allowed set as
p2_glue_cluster.py (CYL=, EXTRA=).
usage: FAMS="7,1;5,3" [PMIN=20] [PMAX=60] [DMAX=2] [TLIM=300] [JOBS=10] CYL=.. EXTRA=..
       python3 p2_family_crystals.py COLS ROWS      (run from search/)"""
import os
import sys
import time
from multiprocessing import Pool

cols, rows = sys.argv[1], sys.argv[2]
sys.argv = [sys.argv[0], cols, rows, '1']            # module setup of p2_glue_cluster
import p2_glue_cluster as pc
from pysat.card import ITotalizer
from pysat.solvers import Cadical195
from p2_glue_torus import torus_solver
from p2_kappa_tori import hnf

DMAX = int(os.environ.get('DMAX', '2'))
TLIM = float(os.environ.get('TLIM', '300'))


def lattice(a, b, P):
    """<(A,0),(S,B)> = {u : b u_x - a u_y = 0 mod P}, as (A, B, S)."""
    x0, s0, r0, r1 = 1, 0, b, a                  # extended gcd: b x0 = 1 mod a
    while r1:
        q = r0 // r1
        r0, r1, x0, s0 = r1, r0 - q * r1, s0, x0 - q * s0
    y0 = (b * x0 - 1) // a
    assert b * x0 - a * y0 == 1, (a, b)
    return hnf((a, b), (P * x0, P * y0))


def crystal(job):
    fam, P = job
    a, b, s = lattice(*fam, P)
    N = a * b
    S, var, X = torus_solver(a, b, s, Cadical195)
    top = len(var)
    g = []
    for j in range(b):
        for i in range(a):
            for tau in (0, 1):
                wv = [X(t + tau, i + wi, j + wj) for (wi, wj, t) in pc.W]
                top += 1
                g.append(top)
                for p in pc.ALLOWED:      # glue indicator -> the window is no allowed pattern
                    req, ok = {}, True
                    for n, v in enumerate(wv):
                        if req.setdefault(v, (p >> n) & 1) != (p >> n) & 1:
                            ok = False
                            break
                    if ok:
                        S.add_clause([-top] + [-v if bit else v for v, bit in req.items()])
    dead = ITotalizer(lits=[-v for v in var.values()], ubound=N + DMAX + 1, top_id=top)
    for cl in dead.cnf.clauses:
        S.add_clause(cl)
    nong = ITotalizer(lits=[-v for v in g], ubound=len(g), top_id=dead.top_id)
    for cl in nong.cnf.clauses:
        S.add_clause(cl)
    deadline = time.time() + TLIM

    def solve(asm):
        while time.time() < deadline:
            S.conf_budget(50000)
            r = S.solve_limited(assumptions=asm)
            if r is not None:
                return r
        return None

    out, m = [], 0
    for d in range(1, DMAX + 1):
        r = False
        while m < len(g):
            r = solve([-dead.rhs[N + d], g[0], -nong.rhs[len(g) - m - 1]])
            if r is not True:
                break
            m = sum(1 for v in g if S.get_model()[v - 1] > 0)
        out.append((m, r is False or m == len(g)))
    S.delete()
    return fam, P, (a, b, s), out


if __name__ == '__main__':
    t0 = time.time()
    fams = [tuple(int(v) for v in f.split(',')) for f in os.environ['FAMS'].split(';')]
    Ps = range(int(os.environ.get('PMIN', '20')), int(os.environ.get('PMAX', '60')) + 1)
    print(f"{cols}x{rows}: {len(pc.ALLOWED)} allowed patterns; largest glue count m (of 2P) at "
          f"deficit <= d = 1..{DMAX} (m+: lower bound), and d/m", flush=True)
    best = {}
    with Pool(int(os.environ.get('JOBS', '10'))) as pool:
        for fam, P, L, out in pool.imap_unordered(crystal, [(f, P) for f in fams for P in Ps]):
            row = " ".join(f"d={d}:{m}{'' if ex else '+'}" for d, (m, ex) in enumerate(out, 1))
            ratio = min((d / m for d, (m, ex) in enumerate(out, 1) if m), default=None)
            print(f"  ({fam[0]},{fam[1]}) P={P} <({L[0]},0),({L[2]},{L[1]})>: {row}"
                  f"{f'  d/m = 1/{1 / ratio:.1f}' if ratio else ''} ({time.time() - t0:.0f}s)", flush=True)
            if ratio and ratio < best.get(fam, (9, None))[0]:
                best[fam] = (ratio, P)
    for fam in fams:
        if fam in best:
            print(f"({fam[0]},{fam[1]}): kappa* <= 1/{1 / best[fam][0]:.1f} (P = {best[fam][1]})", flush=True)
