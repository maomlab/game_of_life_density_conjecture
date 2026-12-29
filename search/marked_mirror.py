"""How far is a solution from the mirror symmetry on blocks of 3 x 4 cells?  (2026-12-29, ROADMAP P.10)

The programme couples the eight images of the blocks (x, y, z) on 3 x 3 cells.  A row also knows (x, y) on four columns a', a, b, c, and the mirror image of a strip is a strip: the law of these
3 x 4 blocks must not change under left-right reflection either.  That constraint adds columns but no rows.  Here: the distance (half the sum of absolute differences) between the law and its mirror
image for the multipliers of a solved point; on 3 x 3 blocks it is a control (the programme enforces it).
usage: marked_mirror.py GRAPH POINT.npz"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402


def law(graph, point):
    """(a', a, b, c letters as 24 bits, mass), silent rows left out; one of a row and its vertical flip, so the flip is averaged in"""
    od = MG.view(graph)
    e, m = MG.multipliers(np.load(point))
    v = np.searchsorted(np.cumsum(od['deg'], dtype=np.int64), e, side='right')
    by, bits = np.asarray(od['c'][e]).astype(np.int64), od['blk'][v].astype(np.int64)
    read = ((bits >> 30 & by >> 6 | bits >> 31 & by >> 7) & 1) == 0
    code, m = ((bits >> 6 & 0x3FFFF) << 6 | (by & 63))[read], m[read].astype(np.float64)
    f3 = np.array([((q & 1) << 2) | (q & 2) | (q >> 2) for q in range(8)])
    fl = np.array([f3[q & 7] | f3[q >> 3] << 3 for q in range(64)])
    turned = sum(fl[code >> s & 63] << s for s in (0, 6, 12, 18))
    P = np.bincount(np.concatenate([code, turned]), np.concatenate([m, m]), 1 << 24)
    return P / P.sum()


def mirror(n):
    w = np.arange(1 << (6 * n))
    return sum((w >> (6 * i) & 63) << (6 * (n - 1 - i)) for i in range(n))


if __name__ == '__main__':
    P = law(*sys.argv[1:3])
    for n in (2, 3, 4):
        Q = P.reshape(64 ** (4 - n), -1).sum(axis=0) if n < 4 else P
        D = np.abs(Q - Q[mirror(n)])
        print(f'3 x {n} blocks of (x, y): {int((Q > 0).sum())} with mass, {int(((Q > 0) & (Q[mirror(n)] == 0)).sum())} of them without mass on the mirror image; distance to the mirror image {D.sum() / 2:.5f}', flush=True)
