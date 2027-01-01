"""The working-set solver of the marked programme (search/marked_work.py) on small graphs, against the plain operator, csrc/marked_prune.c, brute force and a direct solve."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
torch = pytest.importorskip('torch')
from test_marked_strips import gpu, problem, window_set   # noqa: E402, F401


def planes_mask(wl):
    """a window set given by letters (a, b, c), as a mask by x | y << 9"""
    w = np.flatnonzero(wl)
    x, y = [(w >> 12) >> s & 7 | ((w >> 6) >> s & 7) << 3 | (w >> s & 7) << 6 for s in (0, 3)]
    out = np.zeros(1 << 18, dtype=bool)
    out[x | y << 9] = True
    return out


def setup(problem, name, folder):   # noqa: F811
    import marked_graph as MG
    import marked_work as MW
    T, g = problem[2][name][0], str(folder / 'g')
    MG.build(T, problem[1], g, 22)
    return MW, MG, T, g, MW.Full(g, piece=1000)


def some_point(MW, F, op, seed=1):
    """random values in the columns of the operator, and the same point as the solver keeps it"""
    import marked_lp as ML
    y, pt = np.random.default_rng(seed).normal(size=op.nv), MW.Point(F.nv, F.K)
    reps, prep, psgn, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    pt.eta, pt.h = y[0], y[op.o_h:op.o_p].copy()
    pt.phi = np.where((reps[at] == prep) & ~pzero, psgn * y[op.o_p:op.o_u][at], 0.0)
    pt.u[op.cosets] = pt.u[ML.images(op.cosets)[1]] = y[op.o_u:op.o_u + op.o_theta]
    pt.theta[op.pairs] = y[op.o_u + op.o_theta:op.o_t]
    return y, pt


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_rows_through_the_card(problem, name, tmp_path):   # noqa: F811
    """residuals, counts and nearly tight rows of a pass in pieces: those of the operator that holds all rows"""
    import marked_lp as ML
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    assert len(F.pieces) > 3
    ed = MG.load(g)
    op = ML.MarkedOp(ed, T, verbose=False, whole=True)
    y, pt = some_point(MW, F, op)
    want = op.residuals(y).double().cpu().numpy()
    h, P, G = F.dense(pt)
    got = []
    F.sweep(MW.FL.RESID, h, P, G, each=lambda q, r, c, d: got.append(r.cpu().numpy()))
    assert np.abs(np.concatenate(got) - want).max() < 1e-4
    theta = -float(np.quantile(want, 0.7))
    top, cnt, e, s, d, sl = F.near(h, P, G, theta, len(want))
    assert abs(top - want.max()) < 1e-4
    assert all(abs(n - (want > -c).sum()) <= (np.abs(want + c) < 1e-4).sum() for c, n in zip(F.CUTS, cnt))
    src = np.repeat(np.arange(F.nv), ed['deg'])
    clear = np.abs(want + theta) > 1e-4                     # float32 on the card: rows at the cut may fall on either side
    assert np.array_equal(e[clear[e]], np.flatnonzero((want > -theta) & clear))
    assert np.array_equal(s, src[e]) and np.array_equal(d, ed['dst'][e] & 0x7FFFFFFF) and np.abs(sl + want[e]).max() < 1e-4
    cap = len(e) // 3                                       # with a limit: fewer rows, the most violated ones
    _, _, e2, _, _, sl2 = F.near(h, P, G, theta, cap)
    assert 0 < len(e2) <= cap
    assert np.setdiff1d(np.flatnonzero(-want < sl2.max() - 1e-3), e2).size == 0
    i = np.random.default_rng(4).integers(0, len(want), 1000)
    assert np.array_equal(F.places(src[i], ed['c'][i]), i)
    F.detach()


def residuals(MW, F, h, P, G):
    got = []
    F.sweep(MW.FL.RESID, h, P, G, each=lambda q, r, c, d: got.append(r.cpu().numpy()))
    return np.concatenate(got).astype(np.float64)


def counts(F, r):
    return [int((r.astype(np.float32) > np.float32(-c)).sum()) for c in F.CUTS]


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_shortlist(problem, name, tmp_path):   # noqa: F811
    """csrc/marked_short.cu: the rows of a shortlist against the residuals of all rows, what they say about h, and h settled by shortlists against h settled by all rows"""
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    ed, rng = MG.load(g), np.random.default_rng(7)
    src, dst = np.repeat(np.arange(F.nv), ed['deg']), (ed['dst'] & 0x7FFFFFFF).astype(np.int64)
    pt = MW.Point(F.nv, F.K)
    pt.eta, pt.h, pt.phi, pt.theta = 9.0, 6 * rng.normal(size=F.nv), 0.3 * rng.normal(size=len(pt.phi)), 0.3 * rng.normal(size=len(pt.theta))      # so large that no cycle gains
    h, P, G = F.dense(pt)
    r0 = residuals(MW, F, h, P, G)
    up0 = np.zeros(F.nv)
    np.maximum.at(up0, src, r0)
    also, some, first = rng.choice(np.arange(3, dtype=np.uint8), F.N, p=(0.9, 0.09, 0.01)), rng.random(F.nv) < 0.7, np.r_[True, src[1:] != src[:-1]]
    bits = lambda x: np.flatnonzero(np.unpackbits(x.numpy().view(np.uint8), bitorder='little'))   # noqa: E731
    for use_also, rest in ((0, None), (1, None), (1, some)):
        F.also = torch.as_tensor(also) if use_also else None
        ok = np.ones(F.nv, dtype=bool) if rest is None else rest
        up, S, (top, cnt) = F.shortlist(h, P, G, 0.4, None if rest is None else torch.as_tensor(rest, device=F.dev), move=False)
        assert np.abs(up.cpu().numpy() - up0 * ok).max() < 1e-5 and abs(top - r0.max()) < 1e-6 and cnt == counts(F, r0)
        want = first | ((also == 2) & bool(use_also)) | (ok[src] & (r0 - (up0 * ok)[src] > -0.4 * np.where((also == 1) & bool(use_also), MW.STAYS, 1)))
        e = np.concatenate([bits(x[4]) + x[2] for x in S.parts])
        assert len(S.parts) > 3 and S.n == len(e) < F.N and np.array_equal(e, np.flatnonzero(want))
        d, w = (np.concatenate([x[5][i].cpu().numpy() for x in S.parts]) for i in (0, 1))
        assert np.array_equal(d < 0, first[e]) and np.array_equal(d & 0x1FFFFFFF, dst[e]) and np.array_equal((d >> 30 & 1) + 2 * (d >> 29 & 1), also[e] * use_also)
        assert np.abs(w + pt.h[dst[e]] - pt.h[src[e]] - r0[e]).max() < 1e-5
    F.also, pt.core = None, ~some
    a, b, rest = h.clone(), h.clone(), torch.as_tensor(some, device=F.dev)
    F.settle(pt, a, P, G, 0.05, 2000)
    h2, _, big2, left2, top2, cnt2 = F.slim_settled(pt, some, 0.05, 2000)
    r2 = residuals(MW, F, torch.as_tensor(h2, device=F.dev), P, G)
    assert big2 < 1e-6 and left2 == 0 and np.abs(h2 - a.cpu().numpy()).max() < 1e-4 and abs(top2 - r2.max()) < 1e-6 and cnt2 == counts(F, r2)
    n, passes, big, left, top, cnt = F.settled(b, P, G, rest, 0.05, 40, theta=0.4)
    r = residuals(MW, F, b, P, G)
    print(f'{n} sweeps over shortlists, {passes} passes; h differs by {float((a - b).abs().max()):.1e}')
    assert big < 1e-6 and left == 0 and 1 < passes < 40 and float((a - b).abs().max()) < 1e-4 and abs(top - r.max()) < 1e-6 and (r[some[src]] < 2e-6).all() and cnt == counts(F, r)
    F.detach()


@gpu
@pytest.mark.parametrize('wide', ['0', 'inf', 'slim', 'few'])
@pytest.mark.parametrize('name, eta', [('words', 9.0), ('drop', 9.0), ('drop', 1.0)])
def test_choice_by_shortlists(problem, name, eta, wide, tmp_path, monkeypatch):   # noqa: F811
    """Full.choose: the rows it gives are those with slack below theta from the worst row of their vertex (STAYS times that for the rows of an earlier working set), and those with a multiplier, without the ones that lead nowhere; with a card that is large enough and
    one that is not;  eta = 1: with violated cycles"""
    monkeypatch.setenv('HOLD', '0')                          # the h with which the rows were chosen, not the one from before all vertices rose
    few, wide = wide == 'few', 'slim' if wide == 'few' else wide      # few: the lists have no room for all rows below theta
    monkeypatch.setenv('WIDE', '0' if wide == 'slim' else wide)     # 0: by shortlists, inf: by passes over all rows and lists, as where the shortlists have no room, slim: with 10 bytes of the card a vertex
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    ed, rng = MG.load(g), np.random.default_rng(8)
    src, dst = np.repeat(np.arange(F.nv), ed['deg']), (ed['dst'] & 0x7FFFFFFF).astype(np.int64)
    pt, also = MW.Point(F.nv, F.K), rng.choice(np.arange(3, dtype=np.uint8), F.N, p=(0.9, 0.097, 0.003))
    pt.eta, pt.h, pt.phi, pt.theta, pt.core = eta, 6 * rng.normal(size=F.nv), 0.3 * rng.normal(size=len(pt.phi)), 0.3 * rng.normal(size=len(pt.theta)), rng.random(F.nv) < 0.2
    F.also, most = torch.as_tensor(also), None
    if wide != 'inf':                                        # in 2 bits as well as in bytes
        monkeypatch.setenv('SHORT', '1')
        F.also = MW.marks(F)
        for x in (1, 2):
            F.also[np.flatnonzero(also == x)] = x
    for part in (None, 0.5):
        F.most_listed = None if not few else F.most_listed or 0.5 * len(e) if part else None
        fits = lambda rows, nv: rows / most if part else 0.5     # noqa: E731
        if wide == 'slim':
            top, cnt, theta, h1, e, s, d = F.slim_choose(pt, 1.2 * eta, ~pt.core, 0.05, 40, 40, fits)
        else:
            h, P, G = F.dense(pt)
            top, cnt, theta, h1, e, s, d = F.choose(h, P, G, 1.2 * eta, ~torch.as_tensor(pt.core, device=F.dev), 0.05, 40, 40, fits)
        _, P, G = F.dense(pt)
        r = residuals(MW, F, torch.as_tensor(h1, device=F.dev), P, G)
        up = np.zeros(F.nv)
        np.maximum.at(up, src, r)
        assert abs(top - r.max()) < 1e-6 and cnt == counts(F, r) and (eta < 9 or up.max() < 1e-5)
        ok, alive = (also == 2) | (r - up[src] > -theta * np.where(also == 1, MW.STAYS, 1)), np.ones(F.nv, dtype=bool)
        while True:
            k = ok & alive[src] & alive[dst]
            a = (np.bincount(src[k], minlength=F.nv) > 0) & (np.bincount(dst[k], minlength=F.nv) > 0)
            if (a[alive]).all():
                break
            alive &= a
        assert 0 < len(e) and np.array_equal(e, np.flatnonzero(k)) and np.array_equal(s, src[e]) and np.array_equal(d, dst[e])
        if part:
            assert (0 if few else 0.8) * most < len(e) <= most - few
        most = int((0.5 if not few else 1) * len(e))
    F.also = None
    F.detach()


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_rows_picked_by_the_kernel(problem, name, tmp_path):   # noqa: F811
    """csrc/marked_near.cu against the residuals of all rows: with vertices that are not there, slack from the vertex's worst row, and rows that stay in"""
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    ed, rng = MG.load(g), np.random.default_rng(6)
    src, dst = np.repeat(np.arange(F.nv), ed['deg']), (ed['dst'] & 0x7FFFFFFF).astype(np.int64)
    pt = MW.Point(F.nv, F.K)
    pt.h, pt.phi, pt.theta = rng.normal(size=F.nv), rng.normal(size=len(pt.phi)), rng.normal(size=len(pt.theta))
    h, P, G = F.dense(pt)
    got = []
    F.sweep(MW.FL.RESID, h, P, G, each=lambda q, r, c, d: got.append(r.cpu().numpy()))
    r0, theta = np.concatenate(got), 0.3
    alive, up, also = rng.random(F.nv) < 0.8, rng.random(F.nv).astype(np.float32), rng.random(F.N) < 0.01
    on = lambda a: torch.as_tensor(a, device=F.dev)   # noqa: E731
    for use_up, use_also, use_alive in ((0, 0, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)):
        r = r0 - up[src] * use_up
        F.also = torch.as_tensor(also) if use_also else None
        r = np.where(also, 1e3, r) if use_also else r
        want = np.flatnonzero((r > -theta) & ((alive[src] & alive[dst]) | (not use_alive)))
        out, inn = (torch.zeros(F.nv, dtype=torch.bool, device=F.dev) for _ in range(2))
        n, (top, cnt), rows = F.pick(h, P, G, theta, on(up) if use_up else None, on(alive) if use_alive else None, (out, inn), count=True, take=True)
        e, s, d, sl = np.concatenate([x[0].numpy() + x[4] for x in rows]), *(np.concatenate([x[j].numpy() for x in rows]) for j in (1, 2, 3))
        assert len(rows) > 3 and 0 < n == len(want) < F.N and np.array_equal(e, want)
        assert np.array_equal(s, src[want]) and np.array_equal(d, dst[want]) and np.abs(sl + r[want]).max() < 1e-5
        assert np.array_equal(np.flatnonzero(out.cpu().numpy()), np.unique(src[want])) and np.array_equal(np.flatnonzero(inn.cpu().numpy()), np.unique(dst[want]))
        assert top == r0.max() and cnt == [int((r0 > np.float32(-c)).sum()) for c in F.CUTS]
        assert F.pick(h, P, G, theta, on(up) if use_up else None, on(alive) if use_alive else None)[0] == n
    F.also = None
    F.detach()


@gpu
def test_trim(problem, tmp_path):   # noqa: F811
    """what is left has a row in and a row out at every vertex, and it is the largest such set"""
    MW, MG, T, g, F = setup(problem, 'words', tmp_path)
    rng = np.random.default_rng(3)
    s, d = rng.integers(0, F.nv, 3 * F.nv // 2), rng.integers(0, F.nv, 3 * F.nv // 2)
    k, nv, _ = F.trim(s, d)
    left = np.ones(len(s), dtype=bool)
    while True:
        good = np.isin(np.arange(F.nv), s[left]) & np.isin(np.arange(F.nv), d[left])
        new = left & good[s] & good[d]
        if (new == left).all():
            break
        left = new
    assert 0 < left.sum() < len(s)
    assert np.array_equal(np.sort(k), np.flatnonzero(left)) and nv == good.sum()


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_prune_is_that_of_the_C_program(problem, name, tmp_path):   # noqa: F811
    import marked_lp as ML
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    MG.prune(g, g + '_p')
    ed = MG.load(g + '_p')
    ok, alive = F.prune(F.allowed(planes_mask(problem[1])))
    assert np.array_equal(F.key[alive.numpy()], ed['key']) and len(ed['key']) < F.nv
    codes = ML.MarkedOp(ed, T, verbose=False).codes
    assert np.array_equal(np.flatnonzero(ok.numpy()), np.unique(ML.images(codes)))
    # the windows of some of the oscillators alone: the graph built from them
    wl = window_set(problem[0][:3])
    assert wl.sum() < problem[1].sum()
    MG.build(T, wl, str(tmp_path / 'part'), 22)
    MG.prune(str(tmp_path / 'part'), str(tmp_path / 'part_p'))
    part = MG.load(str(tmp_path / 'part_p'))
    ok, alive = F.prune(F.allowed(planes_mask(wl)))
    assert np.array_equal(F.key[alive.numpy()], part['key'])
    F.only(None)


@gpu
def test_stages_reach_the_value_of_the_direct_solve(problem, tmp_path, monkeypatch):   # noqa: F811
    """a part of the windows from nothing, then all: the value never rises within a stage, and at the end it is that of the LP on the pruned graph; the saved state gives the same value"""
    import marked_lp as ML
    import marked_stages as MS
    monkeypatch.setenv('OMEGA_MIN', '1e-4')
    MW, MG, T, g, F = setup(problem, 'words', tmp_path)
    MG.prune(g, g + '_p')
    best = MW.FL.solve(ML.MarkedOp(MG.load(g + '_p'), T, verbose=False), tol=1e-5, max_iter=40000, omega0=1e-2, log=lambda m: None)
    assert best.kkt < 1e-3
    R, state = MS.Run(F, T, str(tmp_path / 'state.npz')), str(tmp_path / 'state.npz')
    seen = dict(phi=np.zeros(64 * F.K, dtype=bool), theta=np.zeros(1 << 18, dtype=bool))
    old, pt, before = F, MW.Point(F.nv, F.K), torch.zeros(MW.NB, dtype=torch.bool)
    for k, wl in enumerate((window_set(problem[0][:3]), problem[1])):
        R.enter(k, planes_mask(wl), before, seen, pt, old)
        value = R.go(rounds=14, iters=3000, ratio=4.0, move=0.3, goal=1e-3, opening=((3000, 1.0, 0.5, 20.0, 20.0), (3000, 1.0, 0.5, 5.0, 2.0)))
        old, pt, before = R.S, R.pt, R.st.ok.clone()
    print('direct', best.primal_obj, best.dual_obj, 'stages', value)
    assert abs(value - best.primal_obj) < 5e-3
    k, seen, pt, stub = MS.resume(R, state)
    R.enter(k, planes_mask(problem[1]), before, seen, pt, stub)
    assert np.array_equal(R.S.key, old.key) and len(R.pt.e) == len(pt.e)
    assert abs(MW.relax(R.S, R.st, R.pt, 0.0)[0] - value) < 5e-3
    # the rounded point: integers on every row, and the independent checker, which takes the whole table and the windows and knows nothing of the solver
    import marked_check as MC
    import marked_work_exact as MX
    from gol_density import pairwin
    # the way without stages: the point that marked_lp.py saves, its value on all rows, the same integers
    op = ML.MarkedOp(MG.load(g + '_p'), T, verbose=False)
    op.save(str(tmp_path / 'point.npz'), best, T)
    del op
    direct = MX.value(g + '_p', str(tmp_path / 'point.npz'), str(tmp_path / 'direct.npz'))
    assert best.dual_obj - 1e-3 < direct < best.primal_obj + 0.02
    MX.positive(g + '_p', str(tmp_path / 'direct.npz'), str(tmp_path / 'direct'))
    Z = np.load(tmp_path / 'direct.exact.npz')
    assert direct <= Z['eta_num'] / Z['D'] < direct + 1e-4
    p = str(tmp_path / 'stage')
    R.S.write(p, g)
    MX.positive(p, state, p)
    cert = dict(np.load(p + '.exact.npz'))
    assert value <= cert['eta_num'] / cert['D'] < value + 1e-4
    np.savez(tmp_path / 'full.npz', **{q: v for q, v in MG.local(3, 2).items() if q != 'flip'})
    np.savez(tmp_path / 'part.npz', tab=T['tab'])
    let = np.flatnonzero(problem[1])
    col = [(let >> 12) & 63, (let >> 6) & 63, let & 63]
    np.save(tmp_path / 'sector.npy', sum(((col[c] >> (r + 3 * t)) & 1) << pairwin.bit_index(c - 1, r - 1, t) for c in range(3) for r in range(3) for t in (0, 1)))
    monkeypatch.setenv('LOG2CAP', '23')
    monkeypatch.setattr(sys, 'argv', ['x', p + '.exact.npz', str(tmp_path / 'full.npz'), str(tmp_path / 'sector.npy'), str(tmp_path / 'w'), str(tmp_path / 'part.npz')])
    MC.main()


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_part_is_the_pruned_graph(problem, name, tmp_path):   # noqa: F811
    """the rows of a stage as a graph of their own: the files that csrc/marked_prune.c writes; and points go there and back"""
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    MG.prune(g, g + '_p')
    ed = MG.load(g + '_p')
    st = MW.Stage(F, planes_mask(problem[1]), torch.zeros(MW.NB, dtype=torch.bool), dict(phi=np.zeros(64 * F.K, dtype=bool), theta=np.zeros(1 << 18, dtype=bool)))
    S = st.compact(F)
    for q in ('key', 'deg', 'blk'):
        assert np.array_equal(getattr(S, q), ed[q]), q
    assert np.array_equal(S.c.numpy(), ed['c']) and np.array_equal(S.dst.numpy() & 0x7FFFFFFF, ed['dst'] & 0x7FFFFFFF) and S.N < F.N
    rng, pt = np.random.default_rng(6), MW.Point(S.nv, F.K)
    pt.h, pt.core = rng.normal(size=S.nv), rng.random(S.nv) < 0.5
    pt.e = np.sort(rng.choice(S.N, 100, replace=False))
    pt.mu = rng.random(100).astype(np.float32)
    up = MW.carry(pt, S, F)
    back = MW.shrink(up, F, S)
    assert np.array_equal(F.c.numpy()[up.e], S.c.numpy()[pt.e]) and np.array_equal(F.key[np.flatnonzero(up.core)], S.key[pt.core])
    for q in ('h', 'core', 'e', 'mu'):
        assert np.array_equal(getattr(back, q), getattr(pt, q)), q


@gpu
@pytest.mark.parametrize('vid', ['0', '1'])
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_value_with_one_copy_of_h(problem, name, vid, tmp_path, monkeypatch):   # noqa: F811
    """relax by slim passes: the value of the other way, and an h with which every row holds"""
    import marked_lp as ML
    monkeypatch.setenv('VID32', vid)
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False, whole=True)
    y, pt = some_point(MW, F, op)
    y[0] = pt.eta = 0.0
    pt.h[:] = 0.0
    monkeypatch.setenv('SLIM', '0')
    want, _ = MW.relax(F, None, pt, 0.0, 4000)
    pt.eta, pt.h[:] = 0.0, 0.0
    monkeypatch.setenv('SLIM', '1')
    value, left = MW.relax(F, None, pt, 0.0, 4000)
    assert left < 1e-4 and value == pt.eta and abs(value - want) < 0.02 * want + 2e-3, (value, want)
    y[0], y[op.o_h:op.o_p] = pt.eta, pt.h
    assert op.residuals(y).max() < 1e-3
    again, left = MW.relax(F, None, pt, 0.0, 4000)           # nothing to do for a point that holds
    assert again < value + 1e-3 and left < 1e-4


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_value_of_a_point(problem, name, tmp_path):   # noqa: F811
    """Full.gain bounds the largest mean gain of a cycle from above, closely; relax gives an h with which every row holds; the value of all rows as a working set is the same"""
    import marked_lp as ML
    MW, MG, T, g, F = setup(problem, name, tmp_path)
    op = ML.MarkedOp(MG.load(g), T, verbose=False, whole=True)
    y, pt = some_point(MW, F, op)
    y[0] = pt.eta = 0.0
    pt.h[:] = y[op.o_h:op.o_p] = 0.0
    w = op.residuals(y).double().cpu().numpy()
    src, dst = np.repeat(np.arange(F.nv), F.deg), F.dst.numpy() & 0x7FFFFFFF
    d, D = np.zeros(F.nv), [np.zeros(F.nv)]                  # Karp: the largest mean weight of a cycle = max over v of min over k of (D_n - D_k) / (n - k), every vertex a start
    for _ in range(F.nv):
        d = np.full(F.nv, -np.inf)
        np.maximum.at(d, src, D[-1][dst] + w)
        D.append(d)
    n, D = F.nv, np.stack(D)
    with np.errstate(invalid='ignore'):
        lam = np.nanmax(np.where(np.isfinite(D[n]), np.min((D[n] - D[:n]) / (n - np.arange(n))[:, None], axis=0), -np.inf))
    h, P, G = F.dense(pt)
    up = F.gain(h, P, G, k=200)
    assert lam - 1e-4 <= up <= lam + 0.1 * abs(lam) + 0.05, (lam, up)
    value, left = MW.relax(F, None, pt, 0.0, 4000)
    assert left < 1e-4
    y[0], y[op.o_h:op.o_p] = pt.eta, pt.h
    assert op.residuals(y).max() < 1e-3
    if name == 'words':                                     # (silent steps do not pay eta: there it is a lower estimate)
        assert abs(value - MW.value_of(op, np.where(np.arange(len(y)) == 0, 0.0, y), k=200)) < 0.1 * abs(lam) + 0.05


@gpu
def test_near_rows_after_trimming_in_passes(problem, tmp_path):   # noqa: F811
    """near_core: the rows that near() and then trim() give, also with rows that are in whatever their slack, and with a limit"""
    import marked_lp as ML
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    y, pt = some_point(MW, F, ML.MarkedOp(MG.load(g), T, verbose=False, whole=True))
    h, P, G = F.dense(pt)
    r = []
    F.sweep(MW.FL.RESID, h, P, G, each=lambda q, x, c, d: r.append(x.cpu().numpy()))
    r = np.concatenate(r)
    theta = -float(np.quantile(r, 0.6))
    top, cnt, e, s, d, sl = F.near(h, P, G, theta, F.N)
    k, *_ = F.trim(s, d)
    want = e[k]
    top2, cnt2, e, s, d, sl = F.near_core([h, P, G], theta, F.N)
    k, *_ = F.trim(s, d)
    assert top2 == top and cnt2 == cnt and len(want) and np.array_equal(e[k], want)
    F.also = torch.as_tensor(np.random.default_rng(0).random(F.N) < 0.1)
    _, _, e, s, d, sl = F.near_core([h, P, G], theta, F.N)
    k, *_ = F.trim(s, d)
    x = np.where(F.also.numpy(), 1e3, r)
    e2 = np.flatnonzero(x > -theta)
    src = np.repeat(np.arange(F.nv), F.deg)
    k2, *_ = F.trim(src[e2], F.dst.numpy()[e2] & 0x7FFFFFFF)
    assert np.array_equal(e[k], e2[k2])
    F.also = torch.zeros(F.N, dtype=torch.bool)
    _, _, e, *_ = F.near_core([h, P, G], theta, len(want) // 2)
    assert 0 < len(e) <= len(want) // 2
    up = np.maximum(np.maximum.reduceat(r, F.first[:-1]), 0)          # slack from the worst row of the source
    F.also = torch.zeros(F.N, dtype=torch.bool)
    _, _, e, s, d, sl = F.near_core([h, P, G, torch.as_tensor(up, dtype=torch.float32, device=F.dev)], theta, F.N)
    k, *_ = F.trim(s, d)
    e2 = np.flatnonzero(r - up[src] > -theta)
    k2, *_ = F.trim(src[e2], F.dst.numpy()[e2] & 0x7FFFFFFF)
    assert len(k2) and np.array_equal(e[k], e2[k2])


@gpu
def test_rows_by_their_detours(problem, tmp_path):   # noqa: F811
    """detours: the least slack of a closed way core -> row -> core, against scipy's shortest paths; near_core with a core gives the rows of least detour"""
    import marked_lp as ML
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import dijkstra
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    y, pt = some_point(MW, F, ML.MarkedOp(MG.load(g), T, verbose=False, whole=True))
    src, dst, rng = np.repeat(np.arange(F.nv), F.deg), F.dst.numpy() & 0x7FFFFFFF, np.random.default_rng(1)
    sl = rng.random(F.N).astype(np.float32)
    core = rng.choice(F.nv, max(2, F.nv // 50), replace=False)
    w = np.full((F.nv, F.nv), np.inf)
    np.minimum.at(w, (src, dst), sl.astype(np.float64) + 1e-9)
    m = csr_matrix((w[np.isfinite(w)], np.nonzero(np.isfinite(w))), shape=w.shape)
    to, back = dijkstra(m, indices=core, min_only=True), dijkstra(m.T.tocsr(), indices=core, min_only=True)
    want = np.minimum(to[src], 1e3) + sl + np.minimum(back[dst], 1e3)
    got = F.detours(src.astype(np.int32), dst.astype(np.int32), sl, torch.as_tensor(core, device=F.dev), sweeps=10000)
    near = want < 900
    assert near.any() and np.allclose(got[near], want[near], atol=2e-3) and (got[~near] > 900).all()
    h, P, G = F.dense(pt)
    r = []
    F.sweep(MW.FL.RESID, h, P, G, each=lambda q, x, c, d: r.append(x.cpu().numpy()))
    theta, core = 1e2, torch.as_tensor(core, device=F.dev)
    _, _, e, s, d, sl = F.near_core([h, P, G], theta, F.N, core=core)
    h, P, G = F.dense(pt)
    _, _, e2, s2, d2, sl2 = F.near_core([h, P, G], theta, len(e) // 3, core=core)
    assert 0 < len(e2) <= len(e) // 3 and np.isin(e2, e).all() and sl2.max() <= np.sort(sl)[len(e) // 3]
    assert np.array_equal(src[e2], s2) and np.array_equal(dst[e2], d2)


@gpu
def test_tight_cycles_far_from_the_core(problem, tmp_path):   # noqa: F811
    """tight_core: every cycle of rows with slack at most x is in, however far from the core; near_core then takes its rows first"""
    import marked_lp as ML
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    src, dst, rng = np.repeat(np.arange(F.nv), F.deg).astype(np.int32), F.dst.numpy() & 0x7FFFFFFF, np.random.default_rng(2)
    sl = rng.choice([2e-5, 0.5], F.N, p=[0.35, 0.65]).astype(np.float32)
    k = sl < 1e-4
    _, lab = connected_components(csr_matrix((np.ones(k.sum()), (src[k], dst[k])), shape=(F.nv, F.nv)), connection='strong')
    size = np.bincount(lab)
    on = (size[lab] > 1) | np.isin(np.arange(F.nv), src[k & (src == dst)])          # vertices on a cycle of tight rows
    core = torch.as_tensor(np.array([0]), device=F.dev)
    got = F.tight_core(src, dst, sl, core, F.N).cpu().numpy()
    assert on.any() and np.isin(np.flatnonzero(on), got).all() and 0 in got and len(got) < F.nv
    assert np.array_equal(F.tight_core(src, dst, sl, core, 0).cpu().numpy(), [0]) or not len(F.trim(src[k], dst[k])[0])
    d = F.detours(src, dst, sl, torch.as_tensor(got, device=F.dev), sweeps=10000)
    inside = k & (lab[src] == lab[dst]) & on[src]
    assert inside.any() and np.allclose(d[inside], sl[inside], atol=1e-6)


@gpu
def test_keys_with_the_pieces(problem, tmp_path):   # noqa: F811
    """slices: the same residuals and the same rises when keys and blocks go to the card piece by piece, also with vertices left out"""
    import marked_lp as ML
    MW, MG, T, g, F = setup(problem, 'drop', tmp_path)
    y, pt = some_point(MW, F, ML.MarkedOp(MG.load(g), T, verbose=False, whole=True))
    F.finish(max(1024, F.N // 7))
    assert len(F.pieces) > 3
    h, P, G = F.dense(pt)

    def both():
        got = []
        for F.slices in (False, True):
            F.detach()
            r, up = [], torch.zeros(F.nv, dtype=torch.float32, device=F.dev)
            F.sweep(MW.FL.RESID, h, P, G, each=lambda q, x, c, d: r.append(x.cpu().numpy()))
            F.sweep(MW.FL.GROW, h, P, G, up)
            assert (F.kd is None) == F.slices
            got.append((np.concatenate(r), up.cpu().numpy()))
        assert np.array_equal(got[0][0], got[1][0]) and np.array_equal(got[0][1], got[1][1])
        return got[0][0]
    a = both()
    F.only(torch.as_tensor(np.random.default_rng(3).random(F.nv) < 0.7))
    b = both()
    F.only(None)
    F.slices = None
    assert not np.array_equal(a, b)


def test_trimming_by_pieces():
    """rows between vertices with a row in and a row out: any piece size gives what the plain fixed point gives"""
    import types

    import torch
    import marked_work as MW
    rng = np.random.default_rng(3)
    for n in (0, 5, 400, 900):
        s, d = rng.integers(0, 300, n).astype(np.int32), rng.integers(0, 300, n).astype(np.int32)
        k = np.arange(n)
        while True:
            good = np.intersect1d(s[k], d[k])
            j = k[np.isin(s[k], good) & np.isin(d[k], good)]
            if len(j) == len(k):
                break
            k = j
        for piece in (7, 64, 1 << 20):
            at, left, _ = MW.Full.trim(types.SimpleNamespace(torch=torch, dev='cpu', nv=300), s, d, piece)
            assert np.array_equal(at, k) and left == len(good)


def test_marks_in_two_bits(monkeypatch):
    """marked_work.Marks does what a tensor of bytes does, for any end of the pieces, and comes back from the file of a point"""
    import types
    import marked_work as MW
    monkeypatch.setattr(MW, 'pinned', lambda t, n, dt: t.empty(n, dtype=dt))
    rng, F = np.random.default_rng(3), types.SimpleNamespace(torch=torch)
    for n in (1, 7, 64, 1001):
        F.N = n
        monkeypatch.setenv('SHORT', '0')
        a = MW.marks(F)
        monkeypatch.setenv('SHORT', '1')
        b = MW.marks(F)
        assert isinstance(b, MW.Marks) and not isinstance(a, MW.Marks) and len(a) == len(b) == n
        for step in range(60):
            e, x = np.flatnonzero(rng.random(n) < rng.random()), int(rng.integers(1, 3))
            if step % 7 == 6:
                a.clamp_(max=1), b.clamp_(max=1)
            elif step % 20 == 19:
                a[:], b[:] = 0, 0
            else:
                a[e], b[e] = x, x
            i, j = sorted(rng.integers(0, n + 1, 2))
            assert torch.equal(b[int(i):int(j)].to('cpu'), a[i:j]) and torch.equal(b[0:n].to('cpu'), a)
            bits = np.packbits(a.numpy())
            assert np.array_equal(b.bits(), bits) and torch.equal(MW.marks(F, bits)[0:n].to('cpu'), a.clamp(max=1))
