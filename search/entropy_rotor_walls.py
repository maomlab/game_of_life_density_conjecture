"""2D tilings built from the rotor words of vertical period 5 (paper/height_functions_period2, q:rough(a);
2026-12-02).

At vertical period 5 the critical graph has components with rotors on every cycle (p2_critical_rotors.py), so
pairs of cycles X, Y through a common state, repeated to a common length L, can be sequenced freely along a
row.  For 2D freedom, tiles of height 5 + h: rows E..4-E of the band are the word (fixed), all other rows
(the band's E outer rows on each side and h extra rows) are free per tile, and every 2 x 2 arrangement of
the two tiles on the 2(5+h) x 2L torus must be a period-2 configuration, each tile with #S = #D.  SAT per
pair.  (A first variant with the whole band fixed and h = 1..4 extra rows shared by the two tiles was
UNSAT for all 120 pairs with L <= 20 as well; it is not in this script.)
usage (from search/): python3 entropy_rotor_walls.py [LMAX [HMAX [E]]]"""
import sys, itertools, math
import numpy as np, networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import p2_critical as PC, hb_discrepancy as HD
from entropy_tiles import life

w = 5
LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20
HMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 4
crit = PC.critical(w, verbose=False); nodes, s, d, _, p = crit
G = nx.DiGraph(); G.add_edges_from(zip(s.tolist(), d.tolist()))


def rot(v):
    c = int(nodes[v]) & ((1 << 2 * w) - 1); return bin((c & 31) ^ (c >> 5)).count('1')


pairs = []
for comp in nx.strongly_connected_components(G):
    H = G.subgraph(comp)
    if H.number_of_edges() <= H.number_of_nodes() or not any(rot(v) for v in comp):
        continue
    cyc = list(itertools.islice(nx.simple_cycles(H), 400))
    for c1, c2 in itertools.combinations(cyc, 2):
        sh = set(c1) & set(c2)
        if not sh:
            continue
        v = min(sh); r = lambda c: c[c.index(v):] + c[:c.index(v)]
        L = math.lcm(len(c1), len(c2))
        if L > LMAX:
            continue
        X = HD.to_config(crit, r(c1) * (L // len(c1))); Y = HD.to_config(crit, r(c2) * (L // len(c2)))
        pairs.append((len(comp), L, X, Y))
print(len(pairs), "pairs with L <=", LMAX, flush=True)


def solve(X, Y, h, e=1):
    """Tile rows: 0..T-1; core rows e..Hb-1-e are the word (fixed); all other rows free per tile."""
    L = X[0].shape[1]; Hb = w; T = Hb + h
    pool = IDPool()
    core = lambda i: e <= i <= Hb - 1 - e
    var = {(k, i, j, t): pool.id((k, i, j, t)) for k in (0, 1) for i in range(T) if not core(i) for j in range(L) for t in (0, 1)}

    def val(tile, i, j, t):
        if core(i):
            return ('c', int((X if tile == 0 else Y)[t][i, j]))
        return var[(tile, i, j, t)]
    cl = set()
    for arr in itertools.product((0, 1), repeat=4):
        R, C = 2 * T, 2 * L
        get = lambda i, j, t: val(arr[2 * ((i % R) // T) + ((j % C) // L)], (i % R) % T, (j % C) % L, t)
        for i in range(R):
            ii = i % T
            if core(ii) and core(ii - 1) and core(ii + 1):
                continue
            for j in range(C):
                for t in (0, 1):
                    win = [get(i, j, t)] + [get(i + di, j + dj, t) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
                    nxt = get(i, j, 1 - t)
                    vars_ = sorted({x for x in win + [nxt] if not isinstance(x, tuple)})
                    for asg in itertools.product((0, 1), repeat=len(vars_)):
                        a = dict(zip(vars_, asg))
                        bit = lambda x: x[1] if isinstance(x, tuple) else a[x]
                        if life(bit(win[0]), sum(bit(x) for x in win[1:])) != bit(nxt):
                            if not vars_:
                                return 'const-fail'
                            cl.add(tuple(sorted((-v if a[v] else v) for v in vars_)))
    cl = [list(c) for c in cl]
    for k, Z in ((0, X), (1, Y)):
        cc = int((Z[0] & Z[1])[e:Hb - e].sum() - ((1 - Z[0]) & (1 - Z[1]))[e:Hb - e].sum())
        free = [v for (kk, i, j, t), v in var.items() if kk == k]
        nfree = len(free) // 2
        target = nfree - cc                      # sum of free bits = #free cells - core charge
        if not 0 <= target <= 2 * nfree:
            return 'charge-range'
        cl += CardEnc.equals(lits=free, bound=target, vpool=pool, encoding=EncType.seqcounter).clauses
    with Cadical153(bootstrap_with=cl) as S:
        if S.solve():
            m = set(l for l in S.get_model() if l > 0)
            pic = lambda k: [''.join(('#' if (X if k == 0 else Y)[0][i, j] & (X if k == 0 else Y)[1][i, j] else '.' if not ((X if k == 0 else Y)[0][i, j] | (X if k == 0 else Y)[1][i, j]) else 'a' if (X if k == 0 else Y)[0][i, j] else 'b') if core(i) else
                                     ('#' if var[(k, i, j, 0)] in m and var[(k, i, j, 1)] in m else '.' if var[(k, i, j, 0)] not in m and var[(k, i, j, 1)] not in m else 'a' if var[(k, i, j, 0)] in m else 'b') for j in range(L)) for i in range(T)]
            return [a + '   ' + b for a, b in zip(pic(0), pic(1))]
        return 'UNSAT'


from collections import Counter
E = int(sys.argv[3]) if len(sys.argv) > 3 else 1
for h in range(0, HMAX + 1):
    st = Counter()
    for comp, L, X, Y in pairs:
        r = solve(X, Y, h, E)
        if isinstance(r, list):
            print(f"h = {h}, component {comp}, L = {L}: SAT, wall:", flush=True)
            for row in r: print("   ", row)
            st['SAT'] += 1
        else:
            st[r] += 1
    print(f"h = {h}: {dict(st)}", flush=True)
