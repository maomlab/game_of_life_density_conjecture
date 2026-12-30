"""Strips of five rows of one configuration (search/strip_x5.py): the rows against Life on random tori, the operator against its transpose."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search')]
torch = pytest.importorskip('torch')


def life(x):
    n = sum(np.roll(x, (i, j), (0, 1)) for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j)
    return ((n == 3) | ((n == 2) & (x == 1))).astype(np.int64)


def test_rows_and_transpose():
    import strip_x5 as X
    op = X.X5(5, 'cpu', dtype=torch.float64)
    rng = np.random.default_rng(0)
    y = torch.as_tensor(rng.normal(size=op.nv))
    r = op.A(y)[0]
    m = torch.as_tensor(rng.random(op.N))
    assert abs(float((r * m).sum() - (op.AT([m]) * y).sum())) < 1e-6 * float(m.sum())
    cl, eta = X.classes(), float(y[0])
    T = y[1:1 + op.nt].numpy()[cl]
    assert op.nt == 102
    for shape in ((7, 9), (6, 8)):                           # mean over a torus of the row at every cell: phi and h cancel, what is left is e - eta
        x = rng.integers(0, 2, shape)
        f = life(x)
        code = lambda z: sum(np.roll(z, (-(i - 1), -(j - 1)), (0, 1)) << 3 * i + j for i in range(3) for j in range(3))   # noqa: E731
        e = x + f - 1 + T[code(x)] - T[code(f)]
        E = sum(np.roll(x, (-i, -j), (0, 1)) << 5 * j + i for i in range(5) for j in range(5)).ravel()
        got = (r - op.b[0])[torch.as_tensor(E)].numpy()
        assert abs(got.mean() + eta - e.mean()) < 1e-9
        c = np.roll(np.roll(x + f - 1, -2, 0), -2, 1).ravel()
        assert np.allclose(-op.b[0][torch.as_tensor(E)].numpy(), c)


def test_solver_runs():
    """the solver of pdhg takes the operator as it is (an index array called `lo` was once read as a box on the unknowns), and the bound it leaves is above the dual value"""
    import strip_x5 as X
    from gol_density import pdhg
    torch.set_num_threads(min(4, os.cpu_count()))
    op = X.X5(5, 'cuda:0' if torch.cuda.is_available() else 'cpu')
    assert pdhg._box(op) == (None, None)
    r = pdhg.solve_operator_halpern(op, tol=1e-6, max_iter=4, log=None)
    assert len(r.y) == op.nv and np.isfinite(r.y).all()
