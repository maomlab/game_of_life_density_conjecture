"""Strip certificates for ALL periods (2026-12-26): the least eta of a regular strip certificate on the pairs (x, y = F(x)), where nothing says F(y) = x.

A pair window is a 3 x 3 block of x and the same block of y = F(x), each cell of y possible for the neighbours seen in x (with F(y) = x too: the 44 919 windows of period 2).  For every infinite row strip read left to right by columns a, b, c, ... (6 bits: 3 cells of x, 3 of y)

    chi(b) + h(next) - h(this) + phi(top history, top c) - phi(bottom history, bottom c) + f(a, b, c) + psi(x block) - psi(y block) <= eta

with chi = +1, 0, -1 for a middle cell alive in both, one, none of x, y.  Summed over a large box and over the p generations of an oscillator: h telescopes along rows, phi along columns,
f (sum 0 on the orbits of the dihedral group) over the eight images of the configuration, and psi in time, because the y of one generation is the x of the next.  So every
oscillator, whatever its period, has average density <= 1/2 + eta / 2.  psi takes the place of the coupling by the exchange of the generations, which only period 2 has.

usage: strip_time_lp.py DEPTH [all|p2] [ipm|gpu]     histories = the last DEPTH letters.  TOL, MAXIT for gpu.  SAVE=x.npz
       strip_time_lp.py table DEPTH OUT.npz            that memory as an automaton.  Larger LPs: ALL_PERIODS=1 with search/strip_implicit_lp.py and the growth loop.
"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
import scipy.sparse.csgraph  # noqa: F401

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))

POP = np.array([bin(i).count('1') for i in range(512)])
T0 = time.time()


def say(m):
    print(f'{m} ({time.time() - T0:.0f}s)', flush=True)


def life9(q):
    """The rule on 3 x 3 blocks: bit r + 3 i for row r of column i; the middle cell is bit 4."""
    n, m = POP[q & ~16], (q >> 4) & 1
    return ((n == 3) | ((m == 1) & (n == 2))).astype(np.int64)


def step_ok(x, y):
    """y may be F(x) on the block: for every cell of the block some choice of its neighbours outside gives the cell of y (the middle cell has none outside)."""
    ok = np.ones(np.broadcast(x, y).shape, dtype=bool)
    for i in range(3):
        for r in range(3):
            near = [(i + d, r + e) for d in (-1, 0, 1) for e in (-1, 0, 1) if (d, e) != (0, 0)]
            inside = [q for q in near if 0 <= q[0] < 3 and 0 <= q[1] < 3]
            n = sum((x >> (q[1] + 3 * q[0])) & 1 for q in inside)
            m, z = (x >> (r + 3 * i)) & 1, (y >> (r + 3 * i)) & 1
            can = np.zeros((2,) + ok.shape, dtype=bool)
            for u in range(9 - len(inside)):
                live = (n + u == 3) | ((m == 1) & (n + u == 2))
                can[0] |= ~live
                can[1] |= live
            ok &= np.where(z == 1, can[1], can[0])
    return ok


def windows(kind):
    """allowed[a, b, c] for the letters (bits 0-2: rows of x, bits 3-5: rows of y)."""
    a, b, c = np.meshgrid(*[np.arange(64)] * 3, indexing='ij')
    x, y = (a & 7) | (b & 7) << 3 | (c & 7) << 6, a >> 3 | (b >> 3) << 3 | (c >> 3) << 6
    ok = step_ok(x, y)
    assert ((y >> 4) & 1 == life9(x))[ok].all()
    if kind == 'p2':
        ok &= step_ok(y, x)
        assert ok.sum() == 44919
    return ok, x, y


def generators(x, y, ok, swap):
    """The allowed windows, their images under a rotation and a reflection of the block (with swap: and the exchange of x and y), and the number of orbits."""
    def move(q, f):
        out = np.zeros_like(q)
        for i in range(3):
            for r in range(3):
                i2, r2 = f(i, r)
                out |= ((q >> (r + 3 * i)) & 1) << (r2 + 3 * i2)
        return out
    code = np.flatnonzero(ok.ravel())
    X, Y = x.ravel()[code], y.ravel()[code]
    idx = np.full(1 << 18, -1, dtype=np.int64)
    idx[X | Y << 9] = np.arange(len(code))
    gens = [idx[move(X, f) | move(Y, f) << 9] for f in (lambda i, r: (2 - r, i), lambda i, r: (2 - i, r))] + ([idx[Y | X << 9]] if swap else [])
    assert all((g >= 0).all() for g in gens), 'windows not closed under the group'
    return code, gens, sp.csgraph.connected_components(sp.coo_matrix((np.ones(len(gens) * len(code)), (np.tile(np.arange(len(code)), len(gens)), np.concatenate(gens)))))[0]


def build(depth, kind):
    ok, x, y = windows(kind)
    code, gens, orbits = generators(x, y, ok, kind == 'p2')
    say(f'{kind}: {len(code)} windows, {orbits} classes')
    # paths of max(depth, 2) letters as vertices, one letter more as edges
    n = max(depth, 2)
    P = np.stack([code >> 12, (code >> 6) & 63, code & 63], axis=1)
    paths = P                                             # allowed words of 3 letters; grow to n + 1
    nxt = [np.flatnonzero(ok.reshape(4096, 64)[ab]) for ab in range(4096)]
    for _ in range(n + 1 - 3):
        ab = paths[:, -2] * 64 + paths[:, -1]
        d = np.array([len(v) for v in nxt])[ab]
        off = np.concatenate([[0], np.cumsum([len(v) for v in nxt])])
        rank = np.arange(d.sum()) - np.repeat(np.concatenate([[0], np.cumsum(d)[:-1]]), d)
        paths = np.column_stack([np.repeat(paths, d, axis=0), np.concatenate(nxt)[np.repeat(off[ab], d) + rank]])
    say(f'depth {depth}: {len(paths)} rows')
    enc = lambda W: (W * 64 ** np.arange(W.shape[1])[::-1]).sum(axis=1)   # noqa: E731
    src, dst = enc(paths[:, :-1]), enc(paths[:, 1:])
    v, inv = np.unique(np.concatenate([src, dst]), return_inverse=True)
    N, nv = len(paths), len(v)
    hs = paths[:, -(depth + 1):]
    top, bot = (hs & 3) | ((hs >> 3) & 3) << 2, ((hs >> 1) & 3) | ((hs >> 4) & 3) << 2
    e16 = lambda W: (W * 16 ** np.arange(W.shape[1])[::-1]).sum(axis=1)   # noqa: E731
    nphi = 16 ** (depth + 1)
    a, b, c = paths[:, -3], paths[:, -2], paths[:, -1]
    w = np.searchsorted(code, a << 12 | b << 6 | c)
    X, Y = x.ravel()[code[w]], y.ravel()[code[w]]
    rows, cols, vals = [], [], []

    def put(col, val):
        rows.append(np.arange(N)), cols.append(col), vals.append(np.full(N, val, dtype=np.float64) if np.isscalar(val) else val)
    o_phi, o_g = nv, nv + nphi
    o_psi = o_g + len(gens) * len(code)
    put(inv[N:], 1.0), put(inv[:N], -1.0)
    put(o_phi + e16(top), 1.0), put(o_phi + e16(bot), -1.0)
    for i, g in enumerate(gens):                          # f = sum over the generators T of g_T(T w) - g_T(w): what sums to 0 on every orbit
        put(o_g + i * len(code) + g[w], 1.0), put(o_g + i * len(code) + w, -1.0)
    if kind != 'p2':
        put(o_psi + X, 1.0), put(o_psi + Y, -1.0)
    nc = o_psi + 512 + 1
    put(np.full(N, nc - 1), -1.0)
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nc))
    chi = ((b >> 1) & 1) + ((b >> 4) & 1) - 1.0
    A.eliminate_zeros()
    return A, -chi, nc


def local_table(n):
    """The automaton that knows the last n letters of a row pair (fewer at the start), for SKEL_TABLE= of strip_implicit_lp.py."""
    num, todo, rows = {(): 0}, [()], []
    for w in todo:
        row = []
        for g in range(16):
            v = (w + (g,))[-n:]
            if v not in num:
                num[v] = len(num)
                todo.append(v)
            row.append(num[v])
        rows.append(row)
    return np.array(rows, dtype=np.int32)


def main():
    if sys.argv[1] == 'table':
        t = local_table(int(sys.argv[2]))
        np.savez_compressed(sys.argv[3], tab=t, old=np.arange(len(t), dtype=np.int32))
        return say(f'{len(t)} states')
    depth, kind, how = int(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else 'all', sys.argv[3] if len(sys.argv) > 3 else 'ipm'
    A, b, nc = build(depth, kind)
    say(f'LP: {A.shape[0]} rows, {nc} columns, {A.nnz} entries')
    cost = np.zeros(nc)
    cost[-1] = 1
    used = np.diff(A.tocsc().indptr) > 0
    if how == 'ipm':
        from scipy.optimize import linprog
        s = linprog(cost[used], A_ub=A[:, used], b_ub=b, bounds=(-10, 10), method='highs-ipm').x
    else:
        from gol_density import pdhg
        op = pdhg.SparseOperator(A[:, used], b, cost[used])
        res = pdhg.solve_operator_halpern(op, tol=float(os.environ.get('TOL', '1e-6')), max_iter=int(os.environ.get('MAXIT', '200000')), log=lambda m: print(m, flush=True), log_every=20.0)
        s = res.y
        say(f'dual value {res.dual_obj:.7f}, kkt {res.kkt:.1e} after {res.iterations} iterations')
    v = float((A[:, used] @ s - b).max())
    say(f'{kind} depth {depth}: eta = {s[-1]:.7f}, density <= {0.5 + s[-1] / 2:.7f}, worst violation {v:.1e}')
    if os.environ.get('SAVE'):
        np.savez(os.environ['SAVE'], x=s, used=np.flatnonzero(used), depth=depth, kind=kind)


if __name__ == '__main__':
    main()
