"""The ties on four columns (search/marked_lp.py: FourTies): the operator, which touches only the places that rows read, gives the rows of the definition written out here, and its transpose is the transpose."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
torch = pytest.importorskip('torch')
from test_marked_strips import gpu, problem   # noqa: E402, F401


def by_definition(ed, A):
    """the part of the ties in every row, A: the value of every number (signs included)"""
    deg = ed['deg'].astype(np.int64)
    v = np.repeat(np.arange(len(deg)), deg)
    by, q = ed['c'].astype(np.int64), ed['blk'][v].astype(np.int64)
    let = [q >> 18 & 63, q >> 12 & 63, q >> 6 & 63, by & 63]                                  # a', a, b, c
    x, y = [l & 7 for l in let], [l >> 3 for l in let]
    n = sum((y[j] >> r) & 1 for j in (1, 2, 3) for r in (0, 1, 2)) - (y[2] >> 1 & 1)
    own = ((n == 3) | ((n == 2) & ((y[2] >> 1 & 1) == 1))).astype(np.int64) ^ (x[2] >> 1 & 1)
    z = [x[0] ^ (q >> 3 & 7), x[1] ^ (q & 7), x[2] ^ (by >> 6 & 1 | own << 1 | (by >> 7) << 2)]
    num = lambda a, b: a[3] | a[2] << 3 | a[1] << 6 | a[0] << 9 | b[1] << 12 | b[0] << 15 | b[2] << 18     # noqa: E731
    m24 = lambda X, Y: X[3] | Y[3] << 3 | X[2] << 6 | X[1] << 9 | X[0] << 12 | Y[1] << 15 | Y[0] << 18 | Y[2] << 21     # noqa: E731
    mirror = A[(1 << 21) + m24(x, y)]
    assert np.array_equal(mirror, -A[(1 << 21) + m24(x[::-1], y[::-1])])                      # odd under left and right
    silent = ((q >> 30 & by >> 6 | q >> 31 & by >> 7) & 1) > 0
    return np.where(silent, 0, A[num(x, y)] - A[num(y, z)] + mirror)


@gpu
@pytest.mark.parametrize('name,tw', [('words', -4), ('words', -5), ('words', -6), ('drop', -5)])
def test_rows_are_those_of_the_definition(problem, name, tw, tmp_path):   # noqa: F811
    import marked_graph as MG
    import marked_lp as ML
    import strip_fast_lp as FL
    T, g = problem[2][name][0], str(tmp_path / 'g')
    MG.build(T, problem[1], g, 22)
    ed = MG.load(g)
    rng = np.random.default_rng(1)
    at, sg, ids = ML.FourTies.columns(tw)
    val = rng.normal(size=len(ids))
    want = by_definition(ed, np.concatenate([val, [0]])[at] * sg)
    op = ML.MarkedOp(ed, T, tw=tw)
    assert op.nt == len(ids) and np.abs(want).max() > 1

    def rows(y):
        r = torch.zeros(op.N, dtype=torch.float32, device=op.dev)
        op.sweep(FL.RESID, *op.expand(torch.as_tensor(y, device=op.dev), 0.0), r)
        return r.cpu().numpy()

    y = np.zeros(op.nv)
    y[op.o_t:] = val
    assert np.abs(rows(y) - want).max() < 1e-5
    y, m = rng.normal(size=op.nv), torch.as_tensor(rng.random(op.N) < 0.1, device=op.dev).float()       # <A y, m> = <y, A^T m>
    op.m.copy_(m)
    h = torch.zeros(op.nh, dtype=torch.float64, device=op.dev)
    op.sweep(FL.ATMU, None, None, None, h)
    op.g.zero_()
    op.g[op.o_h:op.o_p] = h
    op.contract(op.g)
    left, right = float((torch.as_tensor(rows(y), device=op.dev).double() * m).sum()), float((op.g * torch.as_tensor(y, device=op.dev)).sum())
    assert abs(left - right) < 1e-4 * max(1, abs(left))
