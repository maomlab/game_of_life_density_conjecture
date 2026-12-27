"""The exact stage for strips with a third generation (search/marked_exact.py, csrc/marked_bf.c): its integer rows, its 64-bit operator, the sweep on the card and the checker in C read the same LP."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
torch = pytest.importorskip('torch')
from test_marked_strips import gpu, problem   # noqa: E402, F401


def setup(problem, name, folder):   # noqa: F811
    import marked_exact as ME
    import marked_graph as MG
    import marked_lp as ML
    _, wl, tables = problem
    T, _ = tables[name]
    g = str(folder / 'g')
    MG.build(T, wl, g, 22)
    ed = MG.load(g)
    op = ML.MarkedOp(ed, T, verbose=False)
    return g, ed, op, ME.Problem(op, ed, T)


@gpu
@pytest.mark.parametrize('name', ['words', 'sea', 'drop'])
def test_rows_agree(problem, name, tmp_path):   # noqa: F811
    g, ed, op, Q = setup(problem, name, tmp_path)
    rng = np.random.default_rng(1)
    A, b = Q.rows(np.arange(op.N))
    # a point of the LP and the same point in the columns of the exact stage
    y = rng.normal(size=op.nv)
    y[0] = 0
    want = op.residuals(y).cpu().numpy()
    reps, prep, psgn, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    phi = np.where((reps[at] == prep) & ~pzero, psgn * y[op.o_p:op.o_u][at], 0).reshape(-1, 64)
    x = Q.from_point(dict(h=y[op.o_h:op.o_p], phi=phi, u=y[op.o_u:op.o_u + op.o_theta], theta=y[op.o_u + op.o_theta:op.o_t]))
    assert np.abs(A @ x - b - want).max() < 1e-4
    assert np.abs(Q.residuals(x).cpu().numpy() - want).max() < 1e-5
    # any point of the exact stage; the operator on all its columns, and its transpose
    x = rng.normal(size=Q.n)
    assert np.abs(A @ x - b - Q.residuals(x).cpu().numpy()).max() < 1e-4
    o2, cols = Q.compact(np.arange(op.N))
    t = lambda v: torch.as_tensor(v, device=o2.dev0)   # noqa: E731
    assert np.abs(o2.A(t(x[cols]))[0].cpu().numpy() - A @ x).max() < 1e-10
    mu = rng.random(op.N)
    assert np.abs(o2.AT([t(mu)]).cpu().numpy() - (A.T @ mu)[cols]).max() < 1e-9
    unused = np.setdiff1d(np.arange(Q.n), cols)
    assert abs(A[:, unused]).sum() == 0


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_checker_finds_the_least_potential(problem, name, tmp_path):   # noqa: F811
    """integers for phi, f, Theta and a value eta that leaves no positive cycle: the checker's potentials are those of a relaxation with the integer rows; at a value far below it finds a cycle"""
    import marked_exact as ME
    g, ed, op, Q = setup(problem, name, tmp_path)
    rng = np.random.default_rng(2)
    D, o = 16, Q.nv + Q.np_
    X = np.concatenate([np.zeros(Q.nv, np.int64), rng.integers(-3, 4, Q.n - Q.nv)])
    reps, prep, psgn, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    PHI = np.where((reps[at] == prep) & ~pzero, psgn, 0).astype(np.int64) * X[Q.nv:o][at]
    F, theta = Q.M[:, :Q.nf] @ X[o:o + Q.nf], X[o + Q.nf:]
    A, b = Q.rows(np.arange(op.N))
    v, d, *_, w = Q.parts(np.arange(op.N))
    weight = A @ X - D * b
    silent = w == Q.nw
    eta = int(weight.max()) * 8                             # at most a few silent steps between two rows that read
    weight = weight - eta * ~silent
    H = np.zeros(Q.nv, dtype=np.int64)
    for _ in range(1000):
        new = H.copy()
        np.maximum.at(new, d, H[v] + weight)
        if (new == H).all():
            break
        H = new
    else:
        raise AssertionError('no fixed point')
    out = str(tmp_path / 'c')
    ME.certify(out, g, op, op.codes, D, PHI, F, theta, Q.pairs, np.zeros(Q.nv, dtype=np.int64), eta)
    assert np.array_equal(np.fromfile(out + '.h', dtype=np.int64), H)
    with pytest.raises(SystemExit):
        ME.certify(out, g, op, op.codes, D, PHI, F, theta, Q.pairs, np.zeros(Q.nv, dtype=np.int64), -eta)
