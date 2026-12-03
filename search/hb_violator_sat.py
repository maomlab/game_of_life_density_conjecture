"""Smallest violator of the half-boundary conjecture HB, by SAT (ROADMAP, track B, 2026-11-26).

HB: in every period-2 configuration, 2 (#S(Q) - #D(Q)) <= (orthogonal edges leaving Q) for every
finite Q.  (Max-flow min-cut: every stator can send one unit to the always-dead cells along
orthogonal edges with at most 1/2 per edge; integrally: two edge-disjoint paths from each stator,
at most two ending at each dead cell.)  This looks for a violator Q inside an m x m box: Life (both
directions) on the (m + 2k) x (m + 2k) box around it (MARGIN=k, default 2), the outer ring free,
Q a nonempty subset of the m x m box with 2 (#S - #D)(Q) - |edges out of Q| >= 1 (GAP=g: >= g).
UNSAT proves that no period-2 configuration has a violator fitting in an m x m box.
PRUNE=1 (default): also the local conditions satisfied by a violator of largest value and fewest
cells (see `build`); ENC: cardinality encoding (default totalizer, 3x faster than seqcounter).
The tight examples (concentric rings, a column of stators) reach equality, so GAP=0 must be SAT.
RECT=wxL,...: rectangular boxes (w rows, L columns) instead of squares, for long thin regions.
ROTOR=1: Q must contain a rotor (with GAP=0: can a tight set contain a rotor?).
NEARROT=d: Q is rotor-free but a rotor lies within Chebyshev distance d of Q (with GAP=0: can a
tight set touch the rotor zone?  d <= MARGIN, so that the rotor is a cell where Life holds).
TORUS=N,...: whole N x N tori (Life everywhere, Q anywhere, wrapping); every solution is real.
QLIFE=1: the period-2 rule is imposed only at the cells of Q (use MARGIN=0): is HB a statement
about Q alone?  Only the removal half of the pruning stays valid (adding a cell to Q would also
impose the rule there).
usage (from search/): [MARGIN=k] [GAP=g] [RECT=wxL,... | TORUS=N,...] python3 hb_violator_sat.py [MMAX [MMIN]]"""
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


def build(m, ncols=None):
    """The CNF for the m x ncols box (default square): (clauses, x, q, W, inner)."""
    pool = IDPool()
    qlife = os.environ.get('QLIFE') == '1'
    if qlife:
        for (i, j) in [(i, j) for i in range(K + 1, K + 1 + m) for j in range(K + 1, K + 1 + (m if ncols is None else ncols))]:
            pool.id(('q', i, j))
    ncols = m if ncols is None else ncols     # the box has m rows and ncols columns
    W, Wc = m + 2 * K + 2, ncols + 2 * K + 2
    x = {(i, j, t): pool.id(('x', i, j, t)) for i in range(W) for j in range(Wc) for t in (0, 1)}
    cl = []
    inner_set = {(i, j) for i in range(K + 1, K + 1 + m) for j in range(K + 1, K + 1 + ncols)}
    for i in range(1, W - 1):
        for j in range(1, Wc - 1):
            if qlife and (i, j) not in inner_set:
                continue
            guard = [-pool.id(('q', i, j))] if qlife else []
            nb = [(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
            for t in (0, 1):
                for mask in range(1 << 9):
                    c, n = mask & 1, bin(mask >> 1).count('1')
                    for nxt in (0, 1):
                        if life(c, n) != nxt:
                            lits = [(-1 if c else 1) * x[(i, j, t)]]
                            lits += [(-1 if (mask >> (k + 1)) & 1 else 1) * x[(a, b, t)] for k, (a, b) in enumerate(nb)]
                            lits.append((-1 if nxt else 1) * x[(i, j, 1 - t)])
                            cl.append(lits + guard)
    inner = [(i, j) for i in range(K + 1, K + 1 + m) for j in range(K + 1, K + 1 + ncols)]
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
    if os.environ.get('PRUNE', '1') == '1' and GAP >= 1:
        # Take a violator Q with the largest value V = 2 (#S - #D)(Q) - |cut| and, among those, the
        # fewest cells.  Moving one cell changes V by an amount fixed by its type and by n, the
        # number of its 4 orthogonal neighbours in Q: removing a dead / rotor / stator cell changes
        # V by 6 - 2n / 4 - 2n / 2 - 2n, adding one by 2n - 6 / 2n - 4 / 2n - 2.  So in such a Q a
        # dead cell has n = 4, a rotor n >= 3, a stator n >= 2; and a box cell outside Q has n < 4,
        # n < 3, n < 2 respectively.  (Cells outside the box are never in Q.)
        from itertools import combinations
        for (i, j) in inner:
            nq = [q.get((i + di, j + dj)) for di, dj in ((0, 1), (1, 0), (0, -1), (-1, 0))]
            a0, a1, qv = x[(i, j, 0)], x[(i, j, 1)], q[(i, j)]
            dead = [a0, a1]                      # clause part meaning "not dead"
            stat = [-a0, -a1]                    # "not stator"
            rotA, rotB = [-a0, a1], [a0, -a1]    # "not rotor of either kind"
            for k in range(4):                   # dead in Q: every neighbour in Q
                cl.append([-qv] + dead + ([nq[k]] if nq[k] else []))
            for c2 in combinations(range(4), 2):         # rotor in Q: >= 3 neighbours in Q
                lits = [nq[k] for k in c2 if nq[k]]
                cl += [[-qv] + rotA + lits, [-qv] + rotB + lits]
            for c3 in combinations(range(4), 3):         # stator in Q: >= 2 neighbours in Q
                cl.append([-qv] + stat + [nq[k] for k in c3 if nq[k]])
            if qlife:
                continue
            for c2 in combinations(range(4), 2):         # stator with >= 2 neighbours in Q is in Q
                if all(nq[k] for k in c2):
                    cl.append(stat + [-nq[k] for k in c2] + [qv])
            for c3 in combinations(range(4), 3):         # rotor with >= 3 neighbours in Q is in Q
                if all(nq[k] for k in c3):
                    lits = [-nq[k] for k in c3]
                    cl += [rotA + lits + [qv], rotB + lits + [qv]]
            if all(nq):                                  # dead with 4 neighbours in Q is in Q
                cl.append(dead + [-n for n in nq] + [qv])
    if os.environ.get('ROTOR'):                # ROTOR=1: Q must contain a rotor cell
        rq = []
        for v in inner:
            r = pool.id(('rq',) + v)
            cl += [[-r, q[v]], [-r, x[v + (0,)], x[v + (1,)]], [-r, -x[v + (0,)], -x[v + (1,)]]]
            rq.append(r)
        cl.append(rq)
    if os.environ.get('NEARROT'):              # NEARROT=d: Q has no rotor, but some cell where Life
        d = int(os.environ['NEARROT'])         # is imposed within Chebyshev distance d of Q is a rotor
        for v in inner:
            cl += [[-q[v], -x[v + (0,)], x[v + (1,)]], [-q[v], x[v + (0,)], -x[v + (1,)]]]
        lc = [(i, j) for i in range(1, W - 1) for j in range(1, Wc - 1)]
        rot = {}
        for u in lc:
            r = pool.id(('rot',) + u)
            cl += [[-r, x[u + (0,)], x[u + (1,)]], [-r, -x[u + (0,)], -x[u + (1,)]]]
            rot[u] = r
        near = []
        for v in inner:
            nr = pool.id(('near',) + v)
            cl.append([-nr, q[v]])
            cl.append([-nr] + [rot[u] for u in lc if max(abs(u[0] - v[0]), abs(u[1] - v[1])) <= d])
            near.append(nr)
        cl.append(near)
    enc = getattr(EncType, os.environ.get('ENC', 'totalizer'))
    card = CardEnc.atmost(lits=[-p for p in plus] + minus + cut, bound=len(plus) - GAP, vpool=pool,
                          encoding=enc)
    return cl + card.clauses, x, q, W, inner


def search(m, ncols=None):
    clauses, x, q, W, inner = build(m, ncols)
    Wc = (m if ncols is None else ncols) + 2 * K + 2
    s = Cadical153(bootstrap_with=clauses)
    t0 = time.time()
    res = s.solve()
    out = None
    if res:
        mdl = set(l for l in s.get_model() if l > 0)
        pic = []
        for i in range(W):
            row = ''
            for j in range(Wc):
                ch = ('S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else
                      '.' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl else
                      'a' if x[(i, j, 0)] in mdl else 'b')
                if (i, j) in q and q[(i, j)] in mdl:
                    ch = {'S': 'Q', '.': 'o', 'a': 'A', 'b': 'B'}[ch]
                row += ch
            pic.append(row)
        out = pic
    return res, time.time() - t0, out


def build_torus(N, C=None, shear=0):
    """HB violator on the whole torus with rows 0..N-1, columns 0..C-1 (default C = N) and the
    identifications (r, c) ~ (r, c + C) ~ (r + N, c + shear) (Life everywhere, Q any set containing the origin, cut
    edges with wrap-around); every solution is a genuine period-2 configuration violating HB (Q =
    the whole torus would be a counterexample to the density conjecture).  Same pruning as `build`."""
    from itertools import combinations
    C = N if C is None else C
    pool = IDPool()

    def cellw(i, j):                          # canonical representative on the twisted torus
        k, i0 = divmod(i, N)
        return i0, (j - k * shear) % C
    x = {(i, j, t): pool.id(('x', i, j, t)) for i in range(N) for j in range(C) for t in (0, 1)}
    X = lambda i, j, t: x[cellw(i, j) + (t,)]     # noqa: E731
    cl = []
    for i in range(N):
        for j in range(C):
            nb = [(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
            for t in (0, 1):
                for mask in range(1 << 9):
                    c, n = mask & 1, bin(mask >> 1).count('1')
                    nxt = 1 - life(c, n)
                    cl.append([(-1 if c else 1) * X(i, j, t)] +
                              [(-1 if (mask >> (k + 1)) & 1 else 1) * X(a, b, t) for k, (a, b) in enumerate(nb)] +
                              [(-1 if nxt else 1) * X(i, j, 1 - t)])
    cells = [(i, j) for i in range(N) for j in range(C)]
    q = {v: pool.id(('q',) + v) for v in cells}
    cl.append([q[(0, 0)]])
    plus, minus = [], []
    for v in cells:
        a = pool.id(('a',) + v); b = pool.id(('b',) + v)
        cl += [[-a, q[v]], [-a, x[v + (0,)]], [-a, x[v + (1,)]], [b, -q[v], x[v + (0,)], x[v + (1,)]]]
        a2 = pool.id(('a2',) + v); b2 = pool.id(('b2',) + v)
        cl += [[-a2, a], [a2, -a], [-b2, b], [b2, -b]]
        plus += [a, a2]; minus += [b, b2]
    cut = []
    for (i, j) in cells:
        for (di, dj) in ((0, 1), (1, 0)):
            u = cellw(i + di, j + dj)
            e = pool.id(('e', i, j, di))
            cl += [[e, -q[(i, j)], q[u]], [e, q[(i, j)], -q[u]]]
            cut.append(e)
    if os.environ.get('PRUNE', '1') == '1':
        for (i, j) in cells:
            nq = [q[cellw(i + di, j + dj)] for di, dj in ((0, 1), (1, 0), (0, -1), (-1, 0))]
            a0, a1, qv = x[(i, j, 0)], x[(i, j, 1)], q[(i, j)]
            dead, stat, rotA, rotB = [a0, a1], [-a0, -a1], [-a0, a1], [a0, -a1]
            for k in range(4):
                cl.append([-qv] + dead + [nq[k]])
            for c2 in combinations(range(4), 2):
                lits = [nq[k] for k in c2]
                cl += [[-qv] + rotA + lits, [-qv] + rotB + lits]
                cl.append(stat + [-nq[k] for k in c2] + [qv])
            for c3 in combinations(range(4), 3):
                cl.append([-qv] + stat + [nq[k] for k in c3])
                lits = [-nq[k] for k in c3]
                cl += [rotA + lits + [qv], rotB + lits + [qv]]
            cl.append(dead + [-n for n in nq] + [qv])
    if os.environ.get('ROTOR'):                # ROTOR=1: Q must contain a rotor cell
        rq = []
        for v in cells:
            r = pool.id(('rq',) + v)
            cl += [[-r, q[v]], [-r, x[v + (0,)], x[v + (1,)]], [-r, -x[v + (0,)], -x[v + (1,)]]]
            rq.append(r)
        cl.append(rq)
        # Q is a proper subset: the whole torus has cut 0 and must not count as tight
        cl.append([-q[v] for v in cells])
    enc = getattr(EncType, os.environ.get('ENC', 'totalizer'))
    card = CardEnc.atmost(lits=[-p for p in plus] + minus + cut, bound=len(plus) - GAP, vpool=pool, encoding=enc)
    return cl + card.clauses, x, q


def search_torus(N):
    clauses, x, q = build_torus(N)
    s = Cadical153(bootstrap_with=clauses)
    t0 = time.time()
    res = s.solve()
    pic = None
    if res:
        mdl = set(l for l in s.get_model() if l > 0)
        pic = [''.join(({'S': 'Q', '.': 'o', 'a': 'A', 'b': 'B'} if q[(i, j)] in mdl else {'S': 'S', '.': '.', 'a': 'a', 'b': 'b'})[
            'S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else '.' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl
            else 'a' if x[(i, j, 0)] in mdl else 'b'] for j in range(N)) for i in range(N)]
    return res, time.time() - t0, pic


if __name__ == '__main__':
    if os.environ.get('TORUS'):                # TORUS=N,N,...: whole tori, every solution is real
        for N in map(int, os.environ['TORUS'].split(',')):
            res, dt, pic = search_torus(N)
            print(f"{N} x {N} torus, gap {GAP}: {'VIOLATOR' if res else 'no violator'} ({dt:.1f}s)", flush=True)
            if res:
                for r in pic:
                    print("   ", r)
        sys.exit(0)
    if os.environ.get('RECT'):                 # RECT=wxL,wxL,...: boxes of w rows and L columns
        for spec in os.environ['RECT'].split(','):
            w, L = map(int, spec.split('x'))
            res, dt, pic = search(w, L)
            print(f"{w} x {L} box, margin {K}, gap {GAP}: {'VIOLATOR' if res else 'no violator'} ({dt:.1f}s)", flush=True)
            if res:
                for r in pic:
                    print("   ", r)
        sys.exit(0)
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
