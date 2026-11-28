"""Second layer of the defect-transport certificate, falsification by SAT (ROADMAP track B).

Layer 1 is the 1x4 edge-flow rule of `defect_transport.py` (values -1, 0, 1 half-units; defined on
essentially every context, unseen ones carry 0).  At a cell v let net0 be its net outflow under the
rule, and

    L(v) = 2 - net0 (stator),  -2 - net0 (dead),  -net0 (rotor):

the outflow that the repair psi must still create (L > 0: charge to send away; L < 0: room to
absorb, -L units).  A repair whose paths have length <= R needs, for every set X of cells,

    sum_{v in X} L+(v)  <=  sum_{v within distance R of X} L-(v)          (capacity-free Hall)

(necessary, not sufficient: edge capacities are ignored).  This script looks for a patch and a set X
violating it: X inside an M x M box, Life (both directions) on the box plus a margin of R + 3 (the
rule's contexts reach 2 cells), distances in the max norm on the grid of cells.  UNSAT: no patch of
that size defeats a radius-R repair this way.  Control: R = 0 must be SAT (the rule leaves defects).
RULE=still: layer 1 is the proved still-life rule applied to the stator set (charge only near rotors).
TORUS=N: the whole N x N torus (Life everywhere, distances wrap): solutions are real periodic
configurations.  (Patch violators at R = 3 did not extend to any torus up to 40 x 40.)
usage (from search/): [TORUS=N] python3 layer2_sat.py R M [M ...]"""
import itertools
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

os.environ.setdefault('CTX', '1x4')
import defect_transport as T     # noqa: E402

LIFE = lambda c, n: int(n == 3 or (c and n == 2))     # noqa: E731
STILL = None
if os.environ.get('RULE') == 'still':     # layer 1 = the proved still-life rule on the stator set
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
    from gol_density import hall as _hall
    _f, _den = _hall.half_boundary_still_rule()
    STILL = [0] * (1 << 12)
    for _k, _v in _f.items():
        STILL[_k] = _v // 2


def rule_tables(nfit=22):
    rule = T.fit(nfit)
    tab = {}
    for kind in ('H', 'V'):
        for a in range(16):
            for b in range(16):
                code = min(a | (b << 4), b | (a << 4))
                tab[(kind, a, b)] = int(round(rule.get((kind, code), 0.0)))
    return tab


def build(R, M, tab, torus=None):
    """torus=N: the whole N x N torus instead of a patch (Life everywhere, distances wrap); every
    solution is then a real periodic configuration."""
    pool = IDPool()
    K = R + 3
    W = torus if torus else M + 2 * K + 2
    x = {(i, j, t): pool.id(('x', i, j, t)) for i in range(W) for j in range(W) for t in (0, 1)}
    if torus:
        xw = x
        x = _Wrap(xw, W)
    cl = []
    rng_life = range(W) if torus else range(1, W - 1)
    for i in rng_life:                         # Life on everything but the outer ring (patch)
        for j in rng_life:
            nb = [(i + a, j + b) for a in (-1, 0, 1) for b in (-1, 0, 1) if a or b]
            for t in (0, 1):
                for mask in range(512):
                    c, n = mask & 1, bin(mask >> 1).count('1')
                    nx = 1 - LIFE(c, n)        # the forbidden next value
                    cl.append([(-1 if c else 1) * x[(i, j, t)]] +
                              [(-1 if (mask >> (k + 1)) & 1 else 1) * x[(a, b, t)] for k, (a, b) in enumerate(nb)] +
                              [(-1 if nx else 1) * x[(i, j, 1 - t)]])
    # cells where L is defined: the box plus R around it (their edges' contexts stay inside Life)
    if torus:
        lo, hi = 0, W
    else:
        lo, hi = K + 1 - R, K + 1 + M + R
    Lcells = [(i, j) for i in range(lo, hi) for j in range(lo, hi)]
    edges = {}

    stv = {}

    def stator(c):                             # literal: cell c is a stator (live in both phases)
        if c not in stv:
            v = pool.id(('st',) + c)
            a0, a1 = x[c + (0,)], x[c + (1,)]
            cl.extend([[-v, a0], [-v, a1], [v, -a0, -a1]])
            stv[c] = v
        return stv[c]

    def edge(kind, i, j):                      # flow literals (pos, neg) of an edge
        key = (kind, i, j)
        if key in edges:
            return edges[key]
        pos, neg = pool.id(('p',) + key), pool.id(('n',) + key)
        cl.append([-pos, -neg])
        if STILL is not None:                  # the still-life rule on the 3 x 4 block of stator bits
            if kind == 'H':
                cells = [(i + dr, j + dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1, 2)]
            else:
                cells = [(i + dc, j + dr) for dr in (-1, 0, 1) for dc in (-1, 0, 1, 2)]
            lits = [stator(c) for c in cells]
            for code in range(1 << 12):
                val = STILL[code]
                guard = [-lits[k] if (code >> k) & 1 else lits[k] for k in range(12)]
                cl.append(guard + ([pos] if val == 1 else [-pos]))
                cl.append(guard + ([neg] if val == -1 else [-neg]))
            edges[key] = (pos, neg)
            return pos, neg
        cells = [(i, j + d) for d in (-1, 0, 1, 2)] if kind == 'H' else [(i + d, j) for d in (-1, 0, 1, 2)]
        for a in range(16):
            for b in range(16):
                val = tab[(kind, a, b)]
                guard = [(-1 if (a >> k) & 1 else 1) * x[cells[k] + (0,)] for k in range(4)] + \
                        [(-1 if (b >> k) & 1 else 1) * x[cells[k] + (1,)] for k in range(4)]
                cl.append(guard + ([pos] if val == 1 else [-pos]))
                cl.append(guard + ([neg] if val == -1 else [-neg]))
        edges[key] = (pos, neg)
        return pos, neg

    plus = {v: {} for v in Lcells}             # plus[v][j]: v contributes >= j units of L+
    minus = {v: {} for v in Lcells}            # minus[v][j]: v has >= j units of L- (forced up)
    for (i, j) in Lcells:
        e = [(edge('H', i, j), 1), (edge('V', i, j), 1), (edge('H', i, j - 1), -1), (edge('V', i - 1, j), -1)]
        a0, a1 = x[(i, j, 0)], x[(i, j, 1)]
        types = {'S': [a0, a1], 'D': [-a0, -a1], 'A': [a0, -a1], 'B': [-a0, a1]}
        for j_ in range(1, 7):
            plus[(i, j)][j_] = pool.id(('L+', i, j, j_))
            minus[(i, j)][j_] = pool.id(('L-', i, j, j_))
        for vals in itertools.product((-1, 0, 1), repeat=4):
            net0 = sum(v * s for v, (_, s) in zip(vals, e))
            elits = []
            for v, ((pos, neg), _) in zip(vals, e):
                elits += [pos] if v == 1 else [neg] if v == -1 else [-pos, -neg]
            for ty, tl in types.items():
                L = {'S': 2 - net0, 'D': -2 - net0}.get(ty, -net0)
                cond = [-l for l in elits + tl]           # clause prefix: "not this combination"
                for j_ in range(1, 7):
                    if L < j_:                           # L+ >= j_ is false here
                        cl.append(cond + [-plus[(i, j)][j_]])
                    if -L >= j_:                         # L- >= j_ is true here
                        cl.append(cond + [minus[(i, j)][j_]])
    if torus:
        inner = [(i, j) for i in range(M) for j in range(M)]     # by translation, X near the origin
    else:
        inner = [(i, j) for i in range(K + 1, K + 1 + M) for j in range(K + 1, K + 1 + M)]
    X = {v: pool.id(('X',) + v) for v in inner}
    Y = {v: pool.id(('Y',) + v) for v in Lcells}       # within distance R of X (forced up)
    wrap = (lambda p: (p[0] % W, p[1] % W)) if torus else (lambda p: p)
    for (i, j) in inner:
        for di in range(-R, R + 1):
            for dj in range(-R, R + 1):
                cl.append([Y[wrap((i + di, j + dj))], -X[(i, j)]])
    cl.append(list(X.values()))
    a_terms, b_terms = [], []
    for v in inner:
        for j_ in range(1, 7):
            a = pool.id(('a', v, j_))
            cl += [[-a, X[v]], [-a, plus[v][j_]]]
            a_terms.append(a)
    for v in Lcells:
        for j_ in range(1, 7):
            b = pool.id(('b', v, j_))
            cl.append([b, -Y[v], -minus[v][j_]])
            b_terms.append(b)
    # sum(a) - sum(b) >= 1  <=>  sum(not a) + sum(b) <= |a| - 1
    cl += CardEnc.atmost(lits=[-a for a in a_terms] + b_terms, bound=len(a_terms) - 1, vpool=pool,
                         encoding=EncType.totalizer).clauses
    return cl, (x.d if torus else x), X, W


class _Wrap(dict):
    """Variables of the torus, indexed with wrap-around."""
    def __init__(self, d, n):
        super().__init__()
        self.d, self.n = d, n

    def __getitem__(self, k):
        return self.d[(k[0] % self.n, k[1] % self.n, k[2])]

    def __contains__(self, k):
        return True


def main(R, Ms):
    tab = rule_tables()
    for M in Ms:
        t0 = time.time()
        N = int(os.environ['TORUS']) if os.environ.get('TORUS') else None
        cl, x, X, W = build(R, M, tab, N)
        s = Cadical153(bootstrap_with=cl)
        res = s.solve()
        where = f"on the {N} x {N} torus" if N else f"(margin {R + 3})"
        print(f"R = {R}, X in a {M} x {M} box {where}: "
              f"{'VIOLATION (no radius-R repair)' if res else 'no violation'} ({len(cl)} clauses, {time.time() - t0:.1f}s)", flush=True)
        if res:
            mdl = set(l for l in s.get_model() if l > 0)
            for i in range(W):
                print("   ", ''.join(('S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else
                                     '.' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl else
                                     'a' if x[(i, j, 0)] in mdl else 'b') if not ((i, j) in X and X[(i, j)] in mdl)
                                    else 'X' for j in range(W)))


if __name__ == '__main__':
    main(int(sys.argv[1]), [int(a) for a in sys.argv[2:]])
