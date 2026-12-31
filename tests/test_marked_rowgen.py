"""The solve on nearly tight rows (search/marked_rowgen.py) on a small graph, against the plain solver and the exact test of its duals."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
torch = pytest.importorskip('torch')
from test_marked_strips import gpu, problem, window_set   # noqa: E402, F401
from test_marked_work import setup                        # noqa: E402


def solved(op, T, path, iters, **more):
    import strip_fast_lp as FL
    r = FL.solve(op, tol=1e-7, max_iter=iters, omega0=1e-2, omega_min=1e-6, log=None, **more)
    op.save(path, r, T)
    return r


@gpu
def test_same_value_from_a_rough_point(problem, tmp_path, monkeypatch):   # noqa: F811
    """from a point after few plain iterations: the value of the plain solver after many, all rows satisfied as well, balanced multipliers, and a file that the plain solver takes up"""
    import marked_lp as ML
    import marked_rowgen as RG
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False)
    solved(op, T, str(tmp_path / 'rough.npz'), 300)
    want = solved(op, T, str(tmp_path / 'fine.npz'), 40000)
    pt = RG.lift(F, T, str(tmp_path / 'rough.npz'), g)
    r, top = RG.solve(F, T, pt, 0.3, [1000, 2000, 30000], 12e9, 10 ** 9, 1e-7, looks=4, bad=1e-3)
    assert abs(r.dual_obj - want.dual_obj) < 1e-3 and top < 2e-3, (r.dual_obj, want.dual_obj, top)
    RG.save(F, T, pt, r, str(tmp_path / 'rg.npz'))
    Z = np.load(tmp_path / 'rg.npz')
    mu2 = MG.per_row(Z, F.N)
    deg, dst = F.deg.astype(np.int64), F.dst.numpy() & 0x7FFFFFFF
    out, inn = np.bincount(np.repeat(np.arange(F.nv), deg), mu2, F.nv), np.bincount(dst, mu2, F.nv)
    assert np.abs(out - inn).max() < 1e-3
    y, mu, om = ML.lift(op, T, str(tmp_path / 'rg.npz'), g)      # the same numbers in the columns of the plain operator
    a, b = op.viol(y)
    assert b < 2.5e-3, b
    assert abs(mu.sum() - mu2.sum()) < 1e-3 * mu.sum()


@gpu
def test_fixed_eta_gives_a_feasible_point(problem, tmp_path):   # noqa: F811
    """FIX_ETA of search/marked_lp.py: a little above the value there is a point that satisfies every row, and the solve finds it"""
    import marked_lp as ML
    import strip_fast_lp as FL
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False)
    want = solved(op, T, str(tmp_path / 'fine.npz'), 40000)
    y, mu, om = ML.lift(op, T, str(tmp_path / 'fine.npz'), g)
    v = want.dual_obj + 2e-3
    op.chi -= v
    r = FL.solve(op, tol=1e-9, max_iter=20000, y0=y, omega0=1e-2, omega_min=1e-6, log=None, fixed=True)
    op.chi += v
    assert r.y[0] == 0
    r.y[0] = v
    assert op.viol(r.y)[1] < 1e-4


@gpu
def test_fixed_eta_on_nearly_tight_rows(problem, tmp_path):   # noqa: F811
    """the same on the nearly tight rows; and the value of the point on all rows is what was asked for"""
    import marked_lp as ML
    import marked_rowgen as RG
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False)
    want = solved(op, T, str(tmp_path / 'fine.npz'), 20000)
    pt, v = RG.lift(F, T, str(tmp_path / 'fine.npz'), g), want.dual_obj + 3e-3
    r, top = RG.solve(F, T, pt, 0.3, [3000, 6000, 6000], 12e9, 10 ** 9, 1e-9, looks=4, bad=1e-4, fix=v)
    assert pt.eta == v and top < 1e-4, top
    value, left = MW.relax(F, None, pt)
    assert value < v + 1e-3, value
    # with more room it ends as soon as every row holds, and the value on all rows is eta itself
    pt, v, n = RG.lift(F, T, str(tmp_path / 'fine.npz'), g), want.dual_obj + 2e-2, []
    old = MW.round_
    MW.round_ = lambda *a, **k: n.append(1) or old(*a, **k)
    try:
        r, top = RG.solve(F, T, pt, 0.3, [20000] * 6, 12e9, 10 ** 9, 1e-9, looks=4, bad=1e-4, fix=v)
    finally:
        MW.round_ = old
    assert top <= 1e-7 and len(n) < 6, (top, len(n))
    assert MW.relax(F, None, pt)[0] < v + 1.1e-5             # relax asks for a margin of 1e-5 itself


def test_bound_on_the_moves_follows_the_violations():
    import marked_rowgen as RG
    assert RG.moves_of('0.03 0.02') == [0.03, 0.02] and RG.moves_of('0') == [0.0]
    m, = RG.moves_of('auto 0.03')
    assert m(5.0) == 0.03                                    # the first look says nothing about a step
    assert np.isclose(m(0.1), 0.012) and np.isclose(m(0.01), 0.012) and np.isclose(m(0.001), 0.024) and np.isclose(m(0.001), 0.03) and np.isclose(m(0.0), 0.03)
    for _ in range(20):
        m(1.0)
    assert m(1.0) == 1e-4


@gpu
def test_value_with_the_adaptive_bound(problem, tmp_path):   # noqa: F811
    import marked_lp as ML
    import marked_rowgen as RG
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False)
    solved(op, T, str(tmp_path / 'rough.npz'), 300)
    want = solved(op, T, str(tmp_path / 'fine.npz'), 40000)
    pt = RG.lift(F, T, str(tmp_path / 'rough.npz'), g)
    r, top = RG.solve(F, T, pt, 0.3, [1000] + [3000] * 14, 12e9, 10 ** 9, 1e-7, looks=4, bad=1e-3, moves=RG.moves_of('auto 0.1'))
    assert abs(r.primal_obj - want.dual_obj) < 5e-3 and top < 5e-3, (r.primal_obj, want.dual_obj, top)


@gpu
def test_ceiling_for_the_step_weight(problem, tmp_path):   # noqa: F811
    """omega_max: the weight stays under it, the value is the same"""
    import marked_lp as ML
    import strip_fast_lp as FL
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False)
    a = FL.solve(op, tol=1e-6, max_iter=40000, omega0=1e-2, omega_min=1e-6, log=None)
    b = FL.solve(op, tol=1e-6, max_iter=40000, omega0=1.0, omega_min=1e-6, omega_max=1e-2, log=None)
    assert b.omega <= 1e-2 and abs(a.dual_obj - b.dual_obj) < 2e-4, (a.omega, b.omega, a.dual_obj, b.dual_obj)


def test_small_moves_when_a_solve_goes_on_near_zero(tmp_path, monkeypatch):
    """only from a point of the same table, only near 0, not when eta is fixed, and MOVES_ON='as before' switches it off"""
    import marked_rowgen as RG
    p = str(tmp_path / 'p.npz')
    np.savez(p, dual=1e-4)
    env = dict(WARM=p, WARM_GRAPH='g', MOVES='0.03 0.02 0.01')

    def got(eta=1e-5, **more):
        monkeypatch.setattr(RG, 'E', {**env, **more})
        return RG.near_zero('g', eta), RG.E['MOVES'], RG.E.get('OMEGA_MAX')
    assert got() == (True, '0.005 0.003 0.002 0.001', '1e-5')
    assert got(OMEGA_MAX='1e-4') == (True, '0.005 0.003 0.002 0.001', '1e-4')
    kept = (False, '0.03 0.02 0.01', None)
    assert got(eta=1e-3) == got(WARM_GRAPH='g0') == got(FIX_ETA='1e-4') == got(MOVES_ON='as before') == kept
    np.savez(p, dual=1e-3)
    assert got() == kept


def test_who_goes_on_with_small_moves(monkeypatch):
    import marked_rowgen as RG
    monkeypatch.setattr(RG, 'E', {})
    assert RG.wants_tail(3.0e-4, -2.8e-4, 5.8e-4, 4.5e-2) and RG.wants_tail(-1e-5, 4e-5, 5.3e-5, 1e-4) and RG.wants_tail(1e-6, 1e-6, 1e-6, 2e-3)
    assert not RG.wants_tail(1e-6, 1e-6, 1e-6, 1e-4) and not RG.wants_tail(2e-3, 1e-4, 1e-3, 1e-1) and not RG.wants_tail(-5e-2, 1e-4, 1e-3, 1e-1)


@gpu
def test_the_tail_from_end_to_end(problem, tmp_path, monkeypatch):   # noqa: F811
    """main with a value that counts as near 0: the second set of stretches runs, the value stays right, and a run that was cut off in them goes on there"""
    import marked_lp as ML
    import marked_rowgen as RG
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False)
    solved(op, T, str(tmp_path / 'rough.npz'), 3000)
    want = solved(op, T, str(tmp_path / 'fine.npz'), 40000)
    del op, F
    out, st, said = str(tmp_path / 'out.npz'), str(tmp_path / 'state.npz'), []
    env = dict(WARM=str(tmp_path / 'rough.npz'), WARM_GRAPH=g, STATE=st, NEAR0='-9', NEAR_TAIL='9', KKT_STOP='0', THETA='0.3', STEPS='1000 3000', MOVES='0', MOVES_ON='0.02 0.01', STEPS_TAIL='3000 3000 3000', OMEGA_MAX='1', CARD='12e9', MAXROWS='1e9')
    monkeypatch.setattr(RG.sys, 'argv', ['x', g, out])
    monkeypatch.setattr(RG, 'say', said.append)
    for again in (0, 1):
        monkeypatch.setattr(RG, 'E', dict(env))
        RG.main()
        Z = np.load(out)
        assert sum('near 0 and not settled' in x for x in said) == again + 1 and bool(np.load(st)['tail'])
        assert abs(float(Z['eta']) - want.dual_obj) < 5e-3, (float(Z['eta']), want.dual_obj)
    assert sum('going on after' in x for x in said) == 1


@gpu
def test_goes_on_where_the_card_is_too_small(problem, tmp_path, monkeypatch):   # noqa: F811
    """the shortlists have no room, in a choice of rows or only in the last look: passes over all rows from then on; those have none either, once: only the rows with a multiplier stay.
    The value is that of the plain solver"""
    import marked_lp as ML
    import marked_rowgen as RG
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False)
    solved(op, T, str(tmp_path / 'rough.npz'), 300)
    want = solved(op, T, str(tmp_path / 'fine.npz'), 40000)
    for k, v in dict(SHORT='1', BOTH='40', SLIM='0', COMPACT='1').items():
        monkeypatch.setenv(k, v)
    calls, first, lists, slim, done = [], [True], type(F).shortlist, type(F).slim_choose, type(F).slim_settled

    def short(self, *a, **k):
        calls.append('short')
        if where == 'choice' or self.also is None:
            raise MemoryError('no room')
        return lists(self, *a, **k)

    def passes(self, *a, **k):
        calls.append(int((self.also[0:self.N].to('cpu') == 1).sum()))
        if first.pop() if first else False:
            raise MemoryError('no room')
        return slim(self, *a, **k)

    def look(self, *a, **k):
        calls.append('look')
        return done(self, *a, **k)
    for k, f in dict(shortlist=short, slim_choose=passes, slim_settled=look).items():
        monkeypatch.setattr(type(F), k, f)
    for where in ('choice', 'look'):
        F.cramped, calls[:] = False, []
        pt = RG.lift(F, T, str(tmp_path / 'rough.npz'), g)
        r, top = RG.solve(F, T, pt, 0.3, [1000, 2000, 30000], 12e9, 10 ** 9, 1e-7, looks=4, bad=1e-3)
        assert abs(r.dual_obj - want.dual_obj) < 1e-3 and top < 2e-3, (where, r.dual_obj, want.dual_obj, top)
        if where == 'choice':
            assert calls[0] == 'short' and 'short' not in calls[1:] and calls[2] == 0 and calls[3] > 0 and calls[-1] == 'look', calls
        else:
            assert calls[-2:] == ['short', 'look'] and calls.count('look') == 1 and set(calls) == {'short', 'look'}, calls
