"""Period-2 LP on 3-column strips with the vertical direction handled exactly, and horizontal
transfers that may depend on a finite automaton reading a whole two-column strip.

A configuration of the plane is a sequence of columns.  Take the 3-column strip at columns
x-1, x, x+1, infinite in the vertical direction, in both phases (6 bits per row).  The Life rule
(both directions, A -> B and B -> A) is checked at the middle cell of each row, with partial
constraints at the two side cells.  A certificate is
    dens(middle cell) + G(columns x, x+1) - G(columns x-1, x) <= c  on average along every strip,
with G(two-column strip) = sum_y g(q_y, w_y): w_y is the two-column window on rows y-1, y, y+1
and q_y the state of a deterministic automaton that has read the two-column rows below y.
Summed over x the G terms telescope; along a strip the inequality is a max-mean-cycle condition,
certified by a potential on (two rows of the strip, automaton state left, automaton state right).
With the trivial automaton this is the 3 x 3 pair-window LP (16/31).  Exactness: with G ranging
over all functions of the two-column strip the value is c*_2 (glue strips by a Markov chain in
x), so automata are a sound way to use information from arbitrarily far rows.

usage: python3 strip_lp.py AUTOMATON [args]   (see AUTOMATA below)"""
import sys
import time
import itertools
import numpy as np
import scipy.sparse as sp
import highspy


def life_next(alive, n):
    return 1 if (n == 3 or (alive and n == 2)) else 0


def possible_next(alive, n_visible, hidden):
    return {life_next(alive, n_visible + e) for e in range(hidden + 1)}


def bit(r, c, t):
    return (r >> (c + 3 * t)) & 1


def edge_ok(r0, r1, r2):
    """Rule at the middle cell of row r1 (full neighbourhood) and partial rule at its side cells."""
    for t in (0, 1):
        u = 1 - t
        # middle cell: next phase of (1, r1, t) is (1, r1, u)
        n = sum(bit(r, c, t) for r in (r0, r2) for c in (0, 1, 2)) + bit(r1, 0, t) + bit(r1, 2, t)
        if life_next(bit(r1, 1, t), n) != bit(r1, 1, u):
            return False
        for c, cn in ((0, 1), (2, 1)):
            nv = bit(r0, c, t) + bit(r2, c, t) + bit(r0, cn, t) + bit(r1, cn, t) + bit(r2, cn, t)
            if bit(r1, c, u) not in possible_next(bit(r1, c, t), nv, 3):
                return False
    return True


def proj(r, side):
    """Two-column row (4 bits: col a, col b, phase 0 then 1) of a strip row; side 0 = cols 0,1."""
    c0 = side
    return (bit(r, c0, 0) | bit(r, c0 + 1, 0) << 1 | bit(r, c0, 1) << 2 | bit(r, c0 + 1, 1) << 3)


# ---------------------------------------------------------------- automata over 16-letter rows
class Trivial:
    Q = 1
    def step(self, q, a):
        return 0


class Memory:
    """Remembers a feature of each of the last m two-column rows (feature: row -> {0..F-1})."""
    def __init__(self, m, feature, F):
        self.m, self.feature, self.F = m, feature, F
        self.Q = F ** m
    def step(self, q, a):
        return (q * self.F + self.feature(a)) % self.Q


class LastSeen:
    """State = feature value of the most recent row whose feature is non-zero (0 if none yet)."""
    def __init__(self, feature, F):
        self.feature, self.F, self.Q = feature, F, F
    def step(self, q, a):
        f = self.feature(a)
        return f if f else q


def build(aut):
    """Product edges reachable from (any two rows, start state 0 on both sides); vectorized BFS."""
    rows = range(64)
    E = np.array([(r0, r1, r2) for r0 in rows for r1 in rows for r2 in rows if edge_ok(r0, r1, r2)],
                 dtype=np.int64)
    Q = aut.Q
    step = np.array([[aut.step(q, a) for a in range(16)] for q in range(Q)], dtype=np.int64)
    pL = np.array([proj(r, 0) for r in range(64)]); pR = np.array([proj(r, 1) for r in range(64)])
    pair = E[:, 0] * 64 + E[:, 1]
    order = np.argsort(pair, kind='stable'); E = E[order]; pair = pair[order]
    start = np.searchsorted(pair, np.arange(4097))           # CSR: edges of pair p are start[p]:start[p+1]
    deg = np.diff(start)
    QQ = Q * Q
    seen = np.zeros(4096 * QQ, dtype=bool)
    frontier = np.unique(pair) * QQ                          # qL = qR = 0
    seen[frontier] = True
    S, D = [], []
    while len(frontier):
        pr = frontier // QQ; qL = (frontier // Q) % Q; qR = frontier % Q
        cnt = deg[pr]
        rep = np.repeat(np.arange(len(frontier)), cnt)
        off = np.arange(cnt.sum()) - np.repeat(np.cumsum(cnt) - cnt, cnt)
        ek = start[pr][rep] + off
        r1, r2 = E[ek, 1], E[ek, 2]
        dst = (r1 * 64 + r2) * QQ + step[qL[rep], pL[r1]] * Q + step[qR[rep], pR[r1]]
        S.append(frontier[rep]); D.append(dst)
        new = np.unique(dst[~seen[dst]])
        seen[new] = True
        frontier = new
    S = np.concatenate(S); D = np.concatenate(D)
    pr = S // QQ; qL = (S // Q) % Q; qR = S % Q
    r0, r1 = pr // 64, pr % 64; r2 = D // QQ % 64
    GL = qL * 4096 + (pL[r0] | pL[r1] << 4 | pL[r2] << 8)
    GR = qR * 4096 + (pR[r0] | pR[r1] << 4 | pR[r2] << 8)
    DN = 0.5 * (((r1 >> 1) & 1) + ((r1 >> 4) & 1))
    return S, D, GL, GR, DN, Q


def solve(aut, bound=50.0):
    t0 = time.time()
    src, dst, gL, gR, dens, Q = build(aut)
    # keep only states on cycles (iteratively drop sources and sinks)
    alive = np.ones(len(src), dtype=bool)
    while True:
        s_has_in = np.zeros(64 * 64 * Q * Q, dtype=bool); s_has_in[dst[alive]] = True
        s_has_out = np.zeros(64 * 64 * Q * Q, dtype=bool); s_has_out[src[alive]] = True
        new = alive & s_has_in[src] & s_has_out[dst]
        if new.sum() == alive.sum():
            break
        alive = new
    src, dst, gL, gR, dens = src[alive], dst[alive], gL[alive], gR[alive], dens[alive]
    st, inv = np.unique(np.concatenate([src, dst]), return_inverse=True)
    s, d = inv[:len(src)], inv[len(src):]
    gu, ginv = np.unique(np.concatenate([gL, gR]), return_inverse=True)
    iL, iR = ginv[:len(gL)], ginv[len(gL):]
    nS, nG, nE = len(st), len(gu), len(src)
    # variables: [c, g (nG), pi (nS)];  row e: dens + g[iR] - g[iL] + pi[s] - pi[d] - c <= 0
    r = np.arange(nE)
    rows = np.concatenate([r, r, r, r, r]); vals = np.concatenate([-np.ones(nE), np.ones(nE), -np.ones(nE),
                                                                    np.ones(nE), -np.ones(nE)])
    cols = np.concatenate([np.zeros(nE, dtype=np.int64), 1 + iR, 1 + iL, 1 + nG + s, 1 + nG + d])
    A = sp.csc_matrix((vals, (rows, cols)), shape=(nE, 1 + nG + nS))
    A.sum_duplicates(); A.eliminate_zeros()
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.setOptionValue('solver', 'ipm'); h.setOptionValue('run_crossover', 'off')
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = 1 + nG + nS; lp.num_row_ = nE
    cost = np.zeros(1 + nG + nS); cost[0] = 1
    lo = np.full(1 + nG + nS, -bound); hi = np.full(1 + nG + nS, bound); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(nE, -inf); lp.row_upper_ = -dens
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    x = np.array(h.getSolution().col_value)
    print(f"Q={Q}: states {nS}, edges {nE}, table entries {nG}: c = {x[0]:.6f} ({time.time() - t0:.0f}s)",
          flush=True)
    return x[0]


# features of a two-column row a (4 bits: (col a, col b) in phase 0, then phase 1)
FEATURES = {
    'rotorL': (lambda a: (a & 1) ^ ((a >> 2) & 1), 2),        # left cell of the pair changes state
    'rotor2': (lambda a: ((a & 1) ^ ((a >> 2) & 1)) | (((a >> 1) & 1) ^ ((a >> 3) & 1)) << 1, 4),
    'live0': (lambda a: a & 3, 4),                            # phase-0 cells of the pair
    'statorL': (lambda a: (a & 1) & ((a >> 2) & 1), 2),
    'type': (lambda a: (lambda l, r: l * 4 + r)((a & 1) | ((a >> 2) & 1) << 1,
                                                ((a >> 1) & 1) | ((a >> 3) & 1) << 1), 16),
}

if __name__ == '__main__':
    kind = sys.argv[1]
    if kind == 'trivial':
        solve(Trivial())
    elif kind == 'memory':
        m, fname = int(sys.argv[2]), sys.argv[3]
        f, F = FEATURES[fname]
        solve(Memory(m, f, F))
    elif kind == 'lastseen':
        f, F = FEATURES[sys.argv[2]]
        solve(LastSeen(f, F))
