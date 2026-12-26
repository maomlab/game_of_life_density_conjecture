"""Can a time coupling psi on 3 x 3 blocks give density <= 1/2 for all periods?  A lower bound from tori (2026-12-26).

A certificate of search/strip_time_lp.py proves density(x) + E psi(x) - E psi(F(x)) <= 1/2 + eta / 2 for EVERY configuration x, whatever its orbit.  So a mixture of configurations x_i
(here: all of an m x n torus) whose 3 x 3 block frequencies, averaged over the mixture, are the same before and after one step of F has average density at most that.
The largest density of such a mixture is a linear program: columns the configurations, one equation per class of 3 x 3 blocks under the dihedral group.  Solved by column generation:
for the current psi all 2^(mn) configurations are looked at.  A value above 1/2 means: psi on 3 x 3 blocks is not enough, however long the memory along the rows.

usage: time_coupling_tori.py M N [ROUNDS]       (M N <= 25)"""
import sys
import time

import numpy as np
from scipy.optimize import linprog

POP = np.array([bin(i).count('1') for i in range(512)])
T0 = time.time()


def classes():
    """Class of every 3 x 3 block (bit r + 3 i) under rotations and reflections."""
    q = np.arange(512)

    def move(f):
        out = np.zeros(512, dtype=np.int64)
        for i in range(3):
            for r in range(3):
                i2, r2 = f(i, r)
                out |= ((q >> (r + 3 * i)) & 1) << (r2 + 3 * i2)
        return out
    g, h = move(lambda i, r: (2 - r, i)), move(lambda i, r: (2 - i, r))
    c = q.copy()
    while True:
        n = np.minimum.reduce([c, c[g], c[h]])
        if (n == c).all():
            return np.unique(c, return_inverse=True)[1]
        c = n


CL = classes()
NC = CL.max() + 1
RULE = np.array([(POP[q & ~16] == 3) or ((q >> 4) & 1 and POP[q & ~16] == 2) for q in range(512)])


def blocks(x, m, n):
    """The 3 x 3 block around every cell, for an array of configurations (bit i n + r)."""
    out = []
    for i in range(m):
        for r in range(n):
            b = np.zeros(len(x), dtype=np.int64)
            for d in (-1, 0, 1):
                for e in (-1, 0, 1):
                    b |= ((x >> (((i + d) % m) * n + (r + e) % n)) & 1) << ((e + 1) + 3 * (d + 1))
            out.append(b)
    return out


def step(bl):
    return sum(RULE[b].astype(np.int64) << j for j, b in enumerate(bl))


def column(x, m, n):
    """(density, frequencies of the classes in F(x) minus those in x) of some configurations."""
    b = blocks(x, m, n)
    c = blocks(step(b), m, n)
    A = np.zeros((NC, len(x)))
    for u, v in zip(b, c):
        np.add.at(A, (CL[v], np.arange(len(x))), 1.0 / (m * n))
        np.add.at(A, (CL[u], np.arange(len(x))), -1.0 / (m * n))
    return sum((x >> j) & 1 for j in range(m * n)) / (m * n), A


def main():
    m, n = int(sys.argv[1]), int(sys.argv[2])
    N = m * n
    assert N <= 25 and min(m, n) >= 3
    pool, psi, best, big = [np.zeros(1, dtype=np.int64), np.random.default_rng(0).integers(0, 1 << N, 300)], np.zeros(NC), None, 4.0
    for _ in range(40):                                    # random configurations and what they run into
        pool.append(step(blocks(pool[-1], m, n)))
    pool = np.unique(np.concatenate(pool))
    for it in range(int(sys.argv[3]) if len(sys.argv) > 3 else 40):
        got, top = [], -9.0
        for a in range(0, 1 << N, 1 << 20):               # every configuration with cell values; a chunk's best ones enter the pool
            x = np.arange(a, min(a + (1 << 20), 1 << N), dtype=np.int64)
            b = blocks(x, m, n)
            y = step(b)
            val = sum(((x >> j) & 1).astype(np.float64) + psi[CL][b[j]] for j in range(N))
            for c in blocks(y, m, n):
                val -= psi[CL][c]
            val /= N
            k = np.argpartition(-val, min(60, len(val) - 1))[:60]
            got.append((val[k], x[k]))
            top = max(top, float(val.max()))
        v, x = np.concatenate([g[0] for g in got]), np.concatenate([g[1] for g in got])
        if best is not None and top <= best + 1e-9:
            break
        pool = np.unique(np.concatenate([pool, x[np.argsort(-v)[:600]], [0]]))
        d, A = column(pool, m, n)
        # |psi| <= big: the equations may be missed at that price; exact once nothing is missed
        r = linprog(np.concatenate([-d, np.full(2 * NC, big)]), A_eq=np.vstack([np.hstack([A, np.eye(NC), -np.eye(NC)]), np.concatenate([np.ones(len(pool)), np.zeros(2 * NC)])]),
                    b_eq=np.concatenate([np.zeros(NC), [1.0]]), bounds=(0, None), method='highs')
        missed = float(r.x[len(pool):].sum())
        best, psi = -r.fun, -r.eqlin.marginals[:NC]       # dual: d + psi . (before - after) <= value on the pool
        print(f'{m} x {n}: round {it}, {len(pool)} configurations, mixture value {best:.6f} (missed {missed:.1e}), bound from psi over all {top:.6f} ({time.time() - T0:.0f}s)', flush=True)
    w = np.flatnonzero(r.x[:len(pool)] > 1e-7)
    print(f'{m} x {n}: largest density of a mixture with stationary 3 x 3 frequencies: {best:.7f} ({"complete" if top <= best + 1e-9 else "not complete"}, equations missed by {missed:.1e}), {len(w)} configurations')
    for j in w[np.argsort(-r.x[w])][:6]:
        q, z = int(pool[j]), int(step(blocks(pool[j:j + 1], m, n))[0])
        rows = lambda s: ' '.join(''.join('#' if s >> (i * n + e) & 1 else '.' for e in range(n)) for i in range(m))   # noqa: E731
        print(f'   weight {r.x[j]:.4f}  density {d[j]:.3f} -> {bin(z).count("1") / N:.3f}   {rows(q)}  ->  {rows(z)}')


if __name__ == '__main__':
    main()
