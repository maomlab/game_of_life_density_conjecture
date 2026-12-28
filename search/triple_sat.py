"""Which blocks of three generations exist in the plane?  (2026-12-28, ROADMAP P.8)

A block is x | y << 9 | z << 18 (3 x 3 cells each, bit 3 row + column).  It occurs in some configuration if and only if a 7 x 7 patch X has x in the middle, F(X) has y in the middle of its 5 x 5 cells
and F(F(X)) is z.  The strips only know that (x, y) and (y, z) are windows.  A SAT solver decides each block; the clauses are those of the rule, the block enters as assumptions."""
import itertools
import sys

import numpy as np


def life(o, c, n):
    """clauses of: o is the next state of c with the eight neighbours n"""
    for q in itertools.combinations(n, 4):
        yield [-o] + [-v for v in q]
    for q in itertools.combinations(n, 7):
        yield [-o] + list(q)
    for q in itertools.combinations(n, 3):
        yield [o] + [-v for v in q] + [v for v in n if v not in q]
    for q in itertools.combinations(n, 2):
        rest = [v for v in n if v not in q]
        yield [-o, c] + [-v for v in q] + rest
        yield [o, -c] + [-v for v in q] + rest


def solver(gens=3, before=0, name='cadical153'):
    """the solver and the 9 variables of every one of the `gens` 3 x 3 blocks, oldest first; `before` more generations in front"""
    from pysat.solvers import Solver
    s, n, lay = Solver(name=name), 0, []
    for g in range(gens + before):
        w = 3 + 2 * (gens + before - 1 - g)                  # the last one is 3 x 3
        lay.append((w, np.arange(n + 1, n + w * w + 1).reshape(w, w)))
        n += w * w
    for (w, a), (v, b) in zip(lay, lay[1:]):
        for i in range(v):
            for j in range(v):
                q = a[i:i + 3, j:j + 3].ravel().tolist()
                for cl in life(int(b[i, j]), q[4], q[:4] + q[5:]):
                    s.add_clause(cl)
    mid = [a[(w - 3) // 2:(w + 3) // 2, (w - 3) // 2:(w + 3) // 2].ravel() for w, a in lay[before:]]
    return s, np.concatenate(mid)


def exists(blocks, gens=3, before=0):
    s, v = solver(gens, before)
    out = np.zeros(len(blocks), dtype=bool)
    for i, b in enumerate(np.asarray(blocks).tolist()):
        out[i] = s.solve(assumptions=[int(q) if b >> k & 1 else -int(q) for k, q in enumerate(v)])
    return out


def strip_solver(cols, rows=3, gens=3, before=0, name='cadical153'):
    """as solver, for strips of `rows` x `cols` cells: the variables as an array generation x row x column"""
    from pysat.solvers import Solver
    s, n, lay = Solver(name=name), 0, []
    for g in range(gens + before):
        m = gens + before - 1 - g
        h, w = rows + 2 * m, cols + 2 * m
        lay.append(np.arange(n + 1, n + h * w + 1).reshape(h, w))
        n += h * w
    for a, b in zip(lay, lay[1:]):
        for i in range(b.shape[0]):
            for j in range(b.shape[1]):
                q = a[i:i + 3, j:j + 3].ravel().tolist()
                for cl in life(int(b[i, j]), q[4], q[:4] + q[5:]):
                    s.add_clause(cl)
    return s, np.stack([a[m:a.shape[0] - m, m:a.shape[1] - m] for m, a in zip(range(gens - 1, -1, -1), lay[before:])])


def _images():
    """the eight symmetries on 3 x 3 cells, as maps of the 512 patterns"""
    p = np.arange(9).reshape(3, 3)
    out = []
    for q in (p, p.T):
        for r in range(4):
            to = np.rot90(q, r).ravel()
            out.append(sum(((np.arange(512) >> i) & 1) << int(to[i]) for i in range(9)))
    return out


D4 = _images()


def image(g, b):
    return g[b & 511] | g[(b >> 9) & 511] << 9 | g[b >> 18] << 18


def _part(a):
    return exists(*a)


def all_blocks(windows=None, procs=4):
    """(windows that exist, blocks that exist): boolean arrays by x | y << 9 and x | y << 9 | z << 18; `windows` limits both to a set that is closed under the eight symmetries"""
    import multiprocessing as mp

    def orbits(have, gens, chunk):
        b = np.flatnonzero(have)
        im = np.min([image(g, b) for g in D4], axis=0)
        rep = np.unique(im)
        with mp.Pool(procs) as pool:
            ok = np.concatenate(pool.map(_part, [(rep[i:i + chunk], gens) for i in range(0, len(rep), chunk)], chunksize=1))
        out = np.zeros(len(have), dtype=bool)
        for g in D4:
            out[image(g, rep[ok])] = True
        return out
    win = orbits(np.ones(1 << 18, dtype=bool) if windows is None else windows, 2, 2000)
    have = np.zeros(1 << 27, dtype=bool)
    x, y = (np.flatnonzero(win) & 511), np.flatnonzero(win) >> 9
    for m in range(512):
        first, last = x[y == m], y[x == m]
        have[(first[:, None] | m << 9 | last[None] << 18).ravel()] = True
    return win, orbits(have, 3, 20000), int(have.sum())


if __name__ == '__main__':
    win, blk, n = all_blocks(procs=int(sys.argv[2]) if len(sys.argv) > 2 else 4)
    np.savez_compressed(sys.argv[1], windows=np.packbits(win, bitorder='little'), blocks=np.packbits(blk, bitorder='little'))
    print(f'{int(win.sum())} windows and {int(blk.sum())} blocks of three generations exist in the plane; {n} blocks have two windows that do')
