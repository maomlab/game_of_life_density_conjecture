"""COMPACT=1: the layout with 48 bytes a vertex (csrc/marked_rows_compact.cu) against the one with 72, with phi at all places and only where it is read"""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
torch = pytest.importorskip('torch')
from test_marked_strips import gpu, problem   # noqa: E402, F401


def two(problem, tmp_path, monkeypatch, name='drop', tw=-5, sparse=False):
    import marked_graph as MG
    import marked_lp as ML
    T, g = problem[2][name][0], str(tmp_path / 'g')
    MG.build(T, problem[1], g, 22)
    out = []
    for c in '01':
        monkeypatch.setenv('COMPACT', c)
        out.append(ML.MarkedOp(MG.load(g), T, tw=tw, verbose=False, sparse=sparse))
        assert out[-1].compact == (c == '1')
    if sparse:
        assert out[0].place is None and len(out[1].gP) - 1 == int((out[0].code != 0).sum() + 0) + int(len(out[1].code) - 1 - (out[1].code != 0).sum()) < len(out[0].gP)
    return out


@gpu
@pytest.mark.parametrize('sparse', [False, True])
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_same_operator(problem, name, sparse, tmp_path, monkeypatch):   # noqa: F811
    """rows times a point, multipliers times rows, and the scalings"""
    import strip_fast_lp as FL
    a, b = two(problem, tmp_path, monkeypatch, name, sparse=sparse)
    assert a.g.dtype == torch.float64 and b.g.dtype == torch.float32 and len(b.hist) == len(b.prefix) <= len(a.hist)
    rng = np.random.default_rng(2)
    y, mu = rng.normal(size=a.nv), rng.random(a.N).astype(np.float32)
    r, q = (o.residuals(y).cpu().numpy() for o in (a, b))
    assert np.abs(r - q).max() < 2e-5 and np.abs(r).max() > 1
    got = []
    for o in (a, b):
        o.m.copy_(torch.as_tensor(mu))
        o.accumulate(FL.ATMU, None)
        got.append(o.g.double().cpu().numpy())
    assert np.abs(got[0] - got[1]).max() < 1e-5 * np.abs(got[0]).max() and np.abs(got[0]).max() > 1
    for o in (a, b):
        o.precondition()
    assert float((a.dc / b.dc - 1).abs().max()) < 1e-4 and abs(a.norm() / b.norm() - 1) < 1e-4


@gpu
@pytest.mark.parametrize('box, sparse', [(False, False), (True, False), (True, True)])
def test_same_value(problem, box, sparse, tmp_path, monkeypatch):   # noqa: F811
    """the solver on both, with and without bounds on the numbers behind h"""
    import strip_fast_lp as FL
    got = []
    for o in two(problem, tmp_path, monkeypatch, sparse=sparse):
        if box:
            lo, hi = (torch.full((o.nv - o.o_p,), s * 0.05, dtype=o.real, device=o.dev) for s in (-1, 1))
            o.box = (o.o_p, lo, hi)
            o.lib.cols_box(o.o_p, o.ptr(lo), o.ptr(hi))
        r = FL.solve(o, tol=1e-6, max_iter=60000, omega0=1e-2, omega_min=1e-6, log=None)
        o.lib.cols_box(0, None, None)
        assert r.kkt <= 2e-6, (box, o.compact, r.kkt)
        y = r.y.astype(np.float64)
        if box:
            assert np.abs(y[o.o_p:]).max() < 0.05 + 1e-6
        got.append((r.primal_obj, r.dual_obj, a_b := o.viol(y)[1]))
        assert a_b < 1e-4
    assert abs(got[0][0] - got[1][0]) < 2e-5 and abs(got[0][1] - got[1][1]) < 2e-5, got
