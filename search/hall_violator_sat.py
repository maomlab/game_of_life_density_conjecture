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
MARGIN=k (default 1): Life is imposed on the (m + 2k) x (m + 2k) box around the m x m box (k = 1 is
the setting above); a larger k excludes violators that cannot be continued k cells outward.
RADIUS=R (default 1): the matching may use dead cells within Chebyshev distance R (H1_R); use
MARGIN >= R so that Life holds on every cell that can be matched.
FIXU="r,c;r,c;..." (with TORUS): U is exactly that set of cells.  SLACK=s: allow |N_D(U)| up to
|U| - 1 + s (a sanity check: large s asks only for a configuration with U in the stator).
TORUS=AxB: the same on the whole A x B torus (Life everywhere, U anywhere): SAT there is a genuine
period-2 configuration that violates H1.
PRUNE=1 (off by default; no faster at 5 x 5; not with FIXU): every dead cell next to U is next to two members of U (true for a
violator with the fewest stators); ENC: cardinality encoding (default totalizer).
usage (from search/): [TORUS=AxB,...] [MARGIN=k] python3 hall_violator_sat.py MMAX [MMIN]"""
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

RADIUS = int(os.environ.get('RADIUS', 1))     # match stators to dead cells within this Chebyshev distance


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
        k = int(os.environ.get('MARGIN', 1))
        W = m + 2 * k + 2
        x = {(i, j, t): pool.id(('x', i, j, t)) for i in range(W) for j in range(W) for t in (0, 1)}
        life_cells = [(i, j) for i in range(1, m + 2 * k + 1) for j in range(1, m + 2 * k + 1)]
        inner = [(i, j) for i in range(k + 1, k + 1 + m) for j in range(k + 1, k + 1 + m)]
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
    if torus and os.environ.get('FIXU'):       # U is exactly this shape (cells "r,c;r,c;...")
        fix = {tuple(int(t) for t in rc.split(',')) for rc in os.environ['FIXU'].split(';')}
        fix = {(r % torus[0], c % torus[1]) for r, c in fix}
        cl += [[U[v]] if v in fix else [-U[v]] for v in inner]
    nd = {}
    cells = inner if torus else [(a, b) for a in range(W) for b in range(W)]
    wrap = (lambda a, b: (a % torus[0], b % torus[1])) if torus else (lambda a, b: (a, b))
    for a, b in cells:                         # nd[c] <-> c dead in both phases and adjacent to U
        if True:
            rr = range(-RADIUS, RADIUS + 1)
            adj = sorted({U[wrap(a + di, b + dj)] for di in rr for dj in rr
                          if (di or dj) and wrap(a + di, b + dj) in U})
            if not adj:
                continue
            y = pool.id(('n', a, b))
            nd[(a, b)] = y
            for u in adj:                      # y >= D & u (y may only be forced up)
                cl.append([y, x[(a, b, 0)], x[(a, b, 1)], -u])
            if os.environ.get('PRUNE', '0') == '1' and not os.environ.get('FIXU'):
                # in a violator with the fewest stators, every dead cell next to U is next to at
                # least two members (otherwise dropping its only neighbour leaves a violator)
                for u in adj:
                    cl.append([x[(a, b, 0)], x[(a, b, 1)], -u] + [w for w in adj if w != u])
    lits = list(nd.values()) + [-U[v] for v in inner]
    card = CardEnc.atmost(lits=lits, bound=len(inner) - 1 + int(os.environ.get('SLACK', 0)), vpool=pool,
                          encoding=getattr(EncType, os.environ.get('ENC', 'totalizer')))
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
        print(f"m = {m}, margin {os.environ.get('MARGIN', 1)}: {'VIOLATOR' if res else 'no violator'} fits in an "
              f"{m} x {m} box ({dt:.1f}s)", flush=True)
        if res:
            for r in out[0]:
                print("   ", r)
            print("    U =", out[1])
            break
