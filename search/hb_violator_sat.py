"""Smallest violator of the half-boundary conjecture HB, by SAT (ROADMAP, track B, 2026-11-26).

HB: in every period-2 configuration, 2 (#S(Q) - #D(Q)) <= (orthogonal edges leaving Q) for every
finite Q.  (Max-flow min-cut: every stator can send one unit to the always-dead cells along
orthogonal edges with at most 1/2 per edge; integrally: two edge-disjoint paths from each stator,
at most two ending at each dead cell.)  This looks for a violator Q inside an m x m box: Life (both
directions) on the (m + 2k) x (m + 2k) box around it (MARGIN=k, default 2), the outer ring free,
Q a nonempty subset of the m x m box with 2 (#S - #D)(Q) - |edges out of Q| >= 1 (GAP=g: >= g).
UNSAT proves that no period-2 configuration has a violator fitting in an m x m box.
The tight examples (concentric rings, a column of stators) reach equality, so GAP=0 must be SAT.
usage (from search/): [MARGIN=k] [GAP=g] python3 hb_violator_sat.py MMAX [MMIN]"""
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

K = int(os.environ.get('MARGIN', 2))
GAP = int(os.environ.get('GAP', 1))


def life(c, n):
    return int(n == 3 or (c and n == 2))


def build(m):
    """The CNF for the m x m box: (clauses, x, q, W, inner)."""
    pool = IDPool()
    W = m + 2 * K + 2
    x = {(i, j, t): pool.id(('x', i, j, t)) for i in range(W) for j in range(W) for t in (0, 1)}
    cl = []
    for i in range(1, W - 1):
        for j in range(1, W - 1):
            nb = [(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
            for t in (0, 1):
                for mask in range(1 << 9):
                    c, n = mask & 1, bin(mask >> 1).count('1')
                    for nxt in (0, 1):
                        if life(c, n) != nxt:
                            lits = [(-1 if c else 1) * x[(i, j, t)]]
                            lits += [(-1 if (mask >> (k + 1)) & 1 else 1) * x[(a, b, t)] for k, (a, b) in enumerate(nb)]
                            lits.append((-1 if nxt else 1) * x[(i, j, 1 - t)])
                            cl.append(lits)
    inner = [(i, j) for i in range(K + 1, K + 1 + m) for j in range(K + 1, K + 1 + m)]
    q = {v: pool.id(('q',) + v) for v in inner}
    cl.append(list(q.values()))
    plus, minus = [], []                       # weight +2 for a stator in Q, -2 for a dead cell in Q
    for v in inner:
        a = pool.id(('a',) + v)                # a -> q & S
        cl += [[-a, q[v]], [-a, x[v + (0,)]], [-a, x[v + (1,)]]]
        b = pool.id(('b',) + v)                # q & D -> b
        cl.append([b, -q[v], x[v + (0,)], x[v + (1,)]])
        a2 = pool.id(('a2',) + v)
        cl += [[-a2, a], [a2, -a]]
        b2 = pool.id(('b2',) + v)
        cl += [[-b2, b], [b2, -b]]
        plus += [a, a2]
        minus += [b, b2]
    cut = []
    for (i, j) in inner:                       # each orthogonal edge with an end in Q is cut iff ends differ
        for (di, dj) in ((0, 1), (1, 0), (0, -1), (-1, 0)):
            u = (i + di, j + dj)
            if u in q and u < (i, j):
                continue
            e = pool.id(('e', i, j, di, dj))
            if u in q:
                cl += [[e, -q[(i, j)], q[u]], [e, q[(i, j)], -q[u]]]
            else:
                cl.append([e, -q[(i, j)]])
            cut.append(e)
    # sum(plus) - sum(minus) - sum(cut) >= GAP  <=>  sum(not plus) + sum(minus) + sum(cut) <= |plus| - GAP
    card = CardEnc.atmost(lits=[-p for p in plus] + minus + cut, bound=len(plus) - GAP, vpool=pool,
                          encoding=EncType.seqcounter)
    return cl + card.clauses, x, q, W, inner


def search(m):
    clauses, x, q, W, inner = build(m)
    s = Cadical153(bootstrap_with=clauses)
    t0 = time.time()
    res = s.solve()
    out = None
    if res:
        mdl = set(l for l in s.get_model() if l > 0)
        pic = []
        for i in range(W):
            row = ''
            for j in range(W):
                ch = ('S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else
                      '.' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl else
                      'a' if x[(i, j, 0)] in mdl else 'b')
                if (i, j) in q and q[(i, j)] in mdl:
                    ch = {'S': 'Q', '.': 'o', 'a': 'A', 'b': 'B'}[ch]
                row += ch
            pic.append(row)
        out = pic
    return res, time.time() - t0, out


if __name__ == '__main__':
    mmax = int(sys.argv[1])
    mmin = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for m in range(mmin, mmax + 1):
        res, dt, pic = search(m)
        print(f"m = {m}, margin {K}, gap {GAP}: {'VIOLATOR' if res else 'no violator'} fits in an {m} x {m} box ({dt:.1f}s)", flush=True)
        if res:
            print("    (Q marked: Q = stator, o = dead, A/B = rotors)")
            for r in pic:
                print("   ", r)
            if GAP >= 1:
                break
