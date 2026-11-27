"""Isoperimetric profile of the period-2 excess, by SAT (ROADMAP, track B, re-evaluation 2026-11-25).

For an n x n box Q, M(n) = the largest #S(Q) - #D(Q) over all pairs (A, B) on the (n + 2k + 2)^2 box
with Life in both directions on every cell of the (n + 2k)^2 box (MARGIN=k, default 1) and the outer
ring free.  The restriction of every real period-2 configuration satisfies these clauses, so M(n)
bounds the excess of every n x n box of every period-2 configuration; the period-2 conjecture is
equivalent to M(n) = o(n^2) as MARGIN grows with n (Krylov-Bogolyubov), and M(n) = O(n) is the
local form of the bounded-discrepancy conjecture (BD).  (Always-dead cells need not be dense: the
double stripes, B = complement of A, have no stators and no dead cells at all, so boxes free of
dead cells exist at every size.)

Modes (env):
  (default)        print M(n) for n = NMIN..NMAX, with one optimal patch;
  STILL=1          the same for still lifes (A = B): Elkies' setting, for comparison;
  VIOL=1           M(n) subject to a Hall violator U (radius RADIUS, default 1) inside the box:
                   what a violator costs in excess.
usage (from search/): [MARGIN=k] [STILL=1 | VIOL=1 [RADIUS=R]] python3 excess_sat.py NMAX [NMIN]"""
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

K = int(os.environ.get('MARGIN', 1))
RADIUS = int(os.environ.get('RADIUS', 1))


def life(c, n):
    return int(n == 3 or (c and n == 2))


def encode(n):
    pool = IDPool()
    W = n + 2 * K + 2
    x = {(i, j, t): pool.id(('x', i, j, t)) for i in range(W) for j in range(W) for t in (0, 1)}
    cl = []
    for i in range(1, W - 1):
        for j in range(1, W - 1):
            nb = [(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
            for t in (0, 1):
                for mask in range(1 << 9):
                    c, m = mask & 1, bin(mask >> 1).count('1')
                    for nxt in (0, 1):
                        if life(c, m) != nxt:
                            lits = [(-1 if c else 1) * x[(i, j, t)]]
                            lits += [(-1 if (mask >> (q + 1)) & 1 else 1) * x[(a, b, t)] for q, (a, b) in enumerate(nb)]
                            lits.append((-1 if nxt else 1) * x[(i, j, 1 - t)])
                            cl.append(lits)
    inner = [(i, j) for i in range(K + 1, K + 1 + n) for j in range(K + 1, K + 1 + n)]
    return pool, W, x, cl, inner


def picture(W, x, mdl):
    return [''.join('S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else
                    '.' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl else
                    'a' if x[(i, j, 0)] in mdl else 'b' for j in range(W)) for i in range(W)]


def build_excess(n, viol=False):
    """(clauses, x, W, inner, assume) where assume(t) is the assumption list for excess >= t."""
    pool, W, x, cl, inner = encode(n)
    S = {v: pool.id(('s',) + v) for v in inner}
    D = {v: pool.id(('d',) + v) for v in inner}
    for v in inner:
        cl += [[-S[v], x[v + (0,)]], [-S[v], x[v + (1,)]], [D[v], x[v + (0,)], x[v + (1,)]]]
    if os.environ.get('STILL'):                                # still lifes: both generations equal
        cl += [c for (i, j, t), v in x.items() if t == 0 for c in ([-v, x[(i, j, 1)]], [v, -x[(i, j, 1)]])]
    if viol:                                                   # a Hall violator U inside the box
        U = {v: pool.id(('u',) + v) for v in inner}
        for v in inner:
            cl += [[-U[v], x[v + (0,)]], [-U[v], x[v + (1,)]]]
        cl.append(list(U.values()))
        rr = range(-RADIUS, RADIUS + 1)
        nd = []
        for a in range(W):
            for b in range(W):
                adj = [U[(a + di, b + dj)] for di in rr for dj in rr if (di or dj) and (a + di, b + dj) in U]
                if adj:
                    y = pool.id(('n', a, b))
                    nd.append(y)
                    cl += [[y, x[(a, b, 0)], x[(a, b, 1)], -u] for u in adj]
        card = CardEnc.atmost(lits=nd + [-u for u in U.values()], bound=len(inner) - 1, vpool=pool,
                              encoding=EncType.seqcounter)
        cl += card.clauses
    for spec in filter(None, os.environ.get('SUB', '').split(',')):
        # redundant bounds: every k x k sub-box is a patch with Life on it and a margin of at
        # least K, so its excess is at most the known M(k) (SUB="k:M,k:M,...", margin-K values)
        k, mk = map(int, spec.split(':'))
        r0 = K + 1
        for a in range(r0, r0 + n - k + 1):
            for b in range(r0, r0 + n - k + 1):
                sub = [(i, j) for i in range(a, a + k) for j in range(b, b + k)]
                # excess(sub) <= mk  <=>  sum(S) - sum(D) <= mk  <=>  sum(S) + sum(not D) <= mk + k^2
                c = CardEnc.atmost(lits=[S[v] for v in sub] + [-D[v] for v in sub], bound=mk + len(sub),
                                   vpool=pool, encoding=EncType.totalizer)
                cl += c.clauses
    N = len(inner)
    lits = [-S[v] for v in inner] + [D[v] for v in inner]      # sum(lits) = N - excess
    tot = ITotalizer(lits=lits, ubound=2 * N, top_id=pool.top)
    assume = lambda t: [-tot.rhs[N - t]] if N - t >= 0 else None  # noqa: E731
    return cl + tot.cnf.clauses, x, W, inner, assume, tot


def max_excess(n, viol=False):
    clauses, x, W, inner, assume, tot = build_excess(n, viol)
    N = len(inner)
    s = Cadical153(bootstrap_with=clauses)
    t0 = time.time()
    if not s.solve():
        return None, time.time() - t0, None
    best, mdl = None, None
    while True:                                                # raise the excess until UNSAT
        m = set(l for l in s.get_model() if l > 0)
        ex = sum(1 for v in inner if x[v + (0,)] in m and x[v + (1,)] in m) - \
             sum(1 for v in inner if x[v + (0,)] not in m and x[v + (1,)] not in m)
        best, mdl = ex, m
        bound = N - ex - 1                                     # ask for excess >= ex + 1
        if bound < 0 or not s.solve(assumptions=[-tot.rhs[bound]]):
            break
    return best, time.time() - t0, picture(W, x, mdl)


if __name__ == '__main__':
    nmax = int(sys.argv[1])
    nmin = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for n in range(nmin, nmax + 1):
        viol = bool(os.environ.get('VIOL'))
        best, dt, pic = max_excess(n, viol)
        tag = f", with a radius-{RADIUS} violator" if viol else ", still lifes" if os.environ.get('STILL') else ""
        if best is None:
            print(f"n = {n}, margin {K}{tag}: infeasible ({dt:.1f}s)", flush=True)
            continue
        print(f"n = {n}, margin {K}{tag}: M = {best}  (M/n = {best / n:.3f}, 4n + 4 = {4 * n + 4}) ({dt:.1f}s)", flush=True)
        if pic:
            for r in pic:
                print("   ", r)
