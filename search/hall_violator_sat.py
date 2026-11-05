"""Smallest Hall violator for the radius-1 stator -> dead injection (conjecture H1, ROADMAP).

H1: in every period-2 configuration (still lifes included) the stator S (live in both phases) has an
injection into the always-dead cells D with every stator matched to an adjacent cell.  By Hall's
theorem (and compactness) H1 fails iff some finite U in S has |N(U) & D| < |U|, N = king
neighbourhood.  This SAT search looks for such a U inside an m x m box: two phases on the
(m + 4) x (m + 4) box around it, Life (both directions) at every cell of the (m + 2) x (m + 2) box (so
at U and at all its neighbours), the outer ring free, U a nonempty subset of the stator in the m x m
box, and fewer dead neighbours of U than |U|.  Every real
violator that fits in the box satisfies these clauses, so UNSAT proves that no period-2
configuration has a violator fitting in an m x m box.
TORUS=AxB: the same on the whole A x B torus (Life everywhere, U anywhere): SAT there is a genuine
period-2 configuration that violates H1.
usage (from search/): [TORUS=AxB,...] python3 hall_violator_sat.py MMAX [MMIN]"""
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool


def life(c, n):
    return int(n == 3 or (c and n == 2))


def search(m, torus=None):
    pool = IDPool()
    if torus:
        A, B = torus
        W = max(A, B)
        x = {}
        for i in range(-1, A + 1):
            for j in range(-1, B + 1):
                for t in (0, 1):
                    x[(i, j, t)] = pool.id(('x', i % A, j % B, t))
        life_cells = inner = [(i, j) for i in range(A) for j in range(B)]
    else:
        W = m + 4
        x = {(i, j, t): pool.id(('x', i, j, t)) for i in range(W) for j in range(W) for t in (0, 1)}
        life_cells = [(i, j) for i in range(1, m + 3) for j in range(1, m + 3)]
        inner = [(i, j) for i in range(2, m + 2) for j in range(2, m + 2)]
    cl = []
    for (i, j) in life_cells:                  # Life both ways: forbid bad windows
        nb = [(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
        for t in (0, 1):
            for mask in range(1 << 9):
                c = mask & 1
                n = bin(mask >> 1).count('1')
                for nxt in (0, 1):
                    if life(c, n) != nxt:
                        lits = [(-1 if c else 1) * x[(i, j, t)]]
                        lits += [(-1 if (mask >> (k + 1)) & 1 else 1) * x[(a, b, t)] for k, (a, b) in enumerate(nb)]
                        lits.append((-1 if nxt else 1) * x[(i, j, 1 - t)])
                        cl.append(lits)
    U = {v: pool.id(('u',) + v) for v in inner}
    for v in inner:                            # U subset of S
        cl += [[-U[v], x[v + (0,)]], [-U[v], x[v + (1,)]]]
    cl.append([U[v] for v in inner])           # U nonempty
    nd = {}
    cells = inner if torus else [(a, b) for a in range(W) for b in range(W)]
    wrap = (lambda a, b: (a % torus[0], b % torus[1])) if torus else (lambda a, b: (a, b))
    for a, b in cells:                         # nd[c] <-> c dead in both phases and adjacent to U
        if True:
            adj = sorted({U[wrap(a + di, b + dj)] for di in (-1, 0, 1) for dj in (-1, 0, 1)
                          if (di or dj) and wrap(a + di, b + dj) in U})
            if not adj:
                continue
            y = pool.id(('n', a, b))
            nd[(a, b)] = y
            for u in adj:                      # y >= D & u (y may only be forced up)
                cl.append([y, x[(a, b, 0)], x[(a, b, 1)], -u])
    lits = list(nd.values()) + [-U[v] for v in inner]
    card = CardEnc.atmost(lits=lits, bound=len(inner) - 1, vpool=pool, encoding=EncType.seqcounter)
    s = Cadical153(bootstrap_with=cl + card.clauses)
    t0 = time.time()
    res = s.solve()
    out = None
    if res:
        mdl = set(l for l in s.get_model() if l > 0)
        R_ = range(torus[0]) if torus else range(W)
        C_ = range(torus[1]) if torus else range(W)
        g = [[''.join('S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else
                      'D' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl else
                      'X' if x[(i, j, 0)] in mdl else 'Y' for j in C_)] for i in R_]
        out = ([r[0] for r in g], sorted(v for v in inner if U[v] in mdl))
    return res, time.time() - t0, out


if __name__ == '__main__':
    import os
    if os.environ.get('TORUS'):
        for tt in os.environ['TORUS'].split(','):
            A, B = map(int, tt.split('x'))
            res, dt, out = search(0, (A, B))
            print(f"torus {A} x {B}: {'VIOLATOR (H1 fails)' if res else 'no violator'} ({dt:.1f}s)", flush=True)
            if res:
                for r in out[0]:
                    print("   ", r)
                print("    U =", out[1])
        sys.exit(0)
    mmax = int(sys.argv[1])
    mmin = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for m in range(mmin, mmax + 1):
        res, dt, out = search(m)
        print(f"m = {m}: {'VIOLATOR' if res else 'no violator'} fits in an {m} x {m} box ({dt:.1f}s)", flush=True)
        if res:
            for r in out[0]:
                print("   ", r)
            print("    U =", out[1])
            break
