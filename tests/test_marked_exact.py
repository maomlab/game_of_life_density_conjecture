"""The exact stage for strips with a third generation (search/marked_exact.py, csrc/marked_bf.c): its integer rows, its 64-bit operator, the sweep on the card and the checker in C read the same LP."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
torch = pytest.importorskip('torch')
from test_marked_strips import gpu, problem   # noqa: E402, F401


def setup(problem, name, folder, full=None, tw=0):   # noqa: F811
    import marked_exact as ME
    import marked_graph as MG
    import marked_lp as ML
    _, wl, tables = problem
    T, _ = tables[name] if full is None else (full, None)
    g = str(folder / 'g')
    MG.build(T, wl, g, 22)
    ed = MG.load(g)
    op = ML.MarkedOp(ed, T, tw=tw, verbose=False, double=True)      # as search/marked_exact.py, whatever COMPACT says
    return g, ed, op, ME.Problem(op, ed, T)


@gpu
@pytest.mark.parametrize('name,tw', [('words', 0), ('sea', 0), ('drop', 0), ('words', -5), ('drop', -4), ('drop', -6), ('sea', -5)])
def test_rows_agree(problem, name, tw, tmp_path):   # noqa: F811
    g, ed, op, Q = setup(problem, name, tmp_path, tw=tw)
    rng = np.random.default_rng(1)
    A, b = Q.rows(np.arange(op.N))
    # a point of the LP and the same point in the columns of the exact stage
    y = rng.normal(size=op.nv)
    y[0] = 0
    want = op.residuals(y).cpu().numpy()
    reps, prep, psgn, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    phi = np.where((reps[at] == prep) & ~pzero, psgn * y[op.o_p:op.o_u][at], 0).reshape(-1, 64)
    x = Q.from_point(dict(h=y[op.o_h:op.o_p], phi=phi, u=y[op.o_u:op.o_u + op.o_theta], theta=y[op.o_u + op.o_theta:op.o_t], **(dict(wide=y[op.o_t:], wide_id=op.tid) if tw else {})))
    assert np.abs(A @ x - b - want).max() < 1e-4
    assert np.abs(Q.residuals(x).cpu().numpy() - want).max() < 1e-5
    # any point of the exact stage; the operator on all its columns, and its transpose
    x = rng.normal(size=Q.n)
    assert np.abs(A @ x - b - Q.residuals(x).cpu().numpy()).max() < 1e-4
    some = np.sort(rng.choice(op.N, op.N // 2, replace=False))
    assert np.abs((A @ x - b)[some] + Q.slack(some, x, piece=1000)).max() < 1e-9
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
    os.rename(g + '.dst', g + '.dst.away')                  # targets worked out instead
    ME.certify(out, g, op, op.codes, D, PHI, F, theta, Q.pairs, np.zeros(Q.nv, dtype=np.int64), eta)
    assert np.array_equal(np.fromfile(out + '.h', dtype=np.int64), H)
    with pytest.raises(SystemExit):
        ME.certify(out, g, op, op.codes, D, PHI, F, theta, Q.pairs, np.zeros(Q.nv, dtype=np.int64), -eta)


@gpu
@pytest.mark.parametrize('name,four', [('words', 0), ('drop', 0), ('words', -5), ('drop', -5), ('drop', -6)])
def test_independent_check_has_the_same_threshold(problem, name, four, tmp_path, monkeypatch, capfd):   # noqa: F811
    """the least eta (in steps of 1 / D) that the exact stage's checker accepts for some phi, f, Theta: search/marked_check.py accepts it too, on the whole table, and refuses one less;
    four: with random ties on four columns (marked_lp.FourTies)"""
    import types
    import marked_check as MC
    import marked_lp as ML
    import marked_work as MW
    import marked_work_exact as MX
    import marked_exact as ME
    import marked_graph as MG
    import marked_sea as MS
    k = np.arange(16 ** 2)
    two = (k[:, None] * 16 + np.arange(16)) % 256
    two[two == 3 * 16 + 12] = -1
    full = MG.local(3, 2) if name == 'words' else MS.drop_table(two)
    g, ed, op, Q = setup(problem, name, tmp_path)
    rng = np.random.default_rng(3)
    D, o = 8, Q.nv + Q.np_
    X = np.concatenate([np.zeros(Q.nv, np.int64), rng.integers(-1, 2, Q.n - Q.nv)])
    reps, prep, psgn, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    PHI = np.where((reps[at] == prep) & ~pzero, psgn, 0).astype(np.int64) * X[Q.nv:o][at]
    F, theta, out = Q.M[:, :Q.nf] @ X[o:o + Q.nf], X[o + Q.nf:], str(tmp_path / 'c')
    monkeypatch.setenv('MAXSW', '4000')
    ties = {}
    if four:
        monkeypatch.setattr(MW, 'FOUR', four)
        A, ties = MX.four_integers(types.SimpleNamespace(wide=rng.integers(-1, 2, len(ML.FourTies.columns(four)[2])) / D), D)
        A.tofile(out + '.four')
        assert len(ties['mir']) and bool(len(ties['psi'])) == (four != -6)

    def holds(eta):
        try:
            ME.certify(out, g, op, op.codes, D, PHI, F, theta, Q.pairs, np.zeros(Q.nv, dtype=np.int64), eta, 0)
        except SystemExit:
            return False
        return True
    lo, hi = -64, 128                                       # refused, accepted
    assert not holds(lo) and holds(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if holds(mid) else (mid, hi)
    assert holds(hi)
    np.savez(tmp_path / 'full.npz', **{q: v for q, v in full.items() if q != 'flip'})
    np.savez(tmp_path / 'part.npz', tab=np.fromfile(g + '.tab', dtype=np.int32, offset=4).reshape(-1, 64))
    from gol_density import pairwin
    let = np.flatnonzero(problem[1])
    col = [(let >> 12) & 63, (let >> 6) & 63, let & 63]
    code = sum(((col[c] >> (r + 3 * t)) & 1) << pairwin.bit_index(c - 1, r - 1, t) for c in range(3) for r in range(3) for t in (0, 1))
    np.save(tmp_path / 'sector.npy', code)
    monkeypatch.setenv('LOG2CAP', '23')
    cert = dict(np.load(out + '.exact.npz'), **ties)
    for eta, good in ((hi, True), (hi - 1, False)):
        np.savez(tmp_path / 'cert.npz', **{**cert, 'eta_num': eta})
        monkeypatch.setattr(sys, 'argv', ['x', str(tmp_path / 'cert.npz'), str(tmp_path / 'full.npz'), str(tmp_path / 'sector.npy'), str(tmp_path / 'w'), str(tmp_path / 'part.npz')])
        if good:
            MC.main()
        else:
            with pytest.raises(SystemExit):
                MC.main()
    # the potentials of the exact stage as its start: nothing is left to raise (until 2027-01-01 half of them were given to the wrong vertices, and it took dozens of sweeps)
    import marked_unit as MU
    MU.hint(g, out, str(tmp_path / 'start'))
    part = np.load(tmp_path / 'part.npz')['tab']            # the graph of this test has state numbers of its own
    there = MC.carried(np.repeat(np.arange(1, len(part) + 1)[:, None], 64, axis=1), part, full['tab'])[:, 0]
    to = np.zeros(len(part) + 1, dtype=np.int64)
    to[there] = np.arange(len(there))
    start = np.fromfile(tmp_path / 'start', dtype=np.int64).reshape(-1, 2)
    start[:, 0] = to[(start[:, 0] >> 25) + 1] << 25 | to[(start[:, 0] & 0x1FFFFFF) + 1]
    start.tofile(tmp_path / 'start')
    monkeypatch.setenv('H0', str(tmp_path / 'start'))
    np.savez(tmp_path / 'cert.npz', **cert)
    capfd.readouterr()
    monkeypatch.setattr(sys, 'argv', ['x', str(tmp_path / 'cert.npz'), str(tmp_path / 'full.npz'), str(tmp_path / 'sector.npy'), str(tmp_path / 'w'), str(tmp_path / 'part.npz')])
    MC.main()
    said = ''.join(capfd.readouterr())
    assert ' active, 0 raised' in said and 'sweep 2' not in said, said[-1500:]
    monkeypatch.delenv('H0')
    # a wrong certificate: one value of phi changed
    bad = cert['PHI'].copy()
    i = np.flatnonzero(bad.ravel())[0]
    bad.ravel()[i] += 1
    np.savez(tmp_path / 'cert.npz', **{**cert, 'eta_num': hi, 'PHI': bad})
    with pytest.raises(AssertionError):
        MC.main()
    if four:                                                # a function that is not odd under the mirror image
        np.savez(tmp_path / 'cert.npz', **{**cert, 'eta_num': hi, 'mir': cert['mir'] + (np.arange(len(cert['mir'])) == 0)})
        with pytest.raises(AssertionError):
            MC.main()


def test_printed_bound_is_rounded_up():
    """'density <= ...' must not lie below 1/2 + eta / 2 (rounds 21, 24 and 33 were printed a last digit too low, 2026-12-29)"""
    from fractions import Fraction as Q
    import marked_graph as MG
    assert [MG.bound(n, 1 << 26) for n in (0, 187119, 205911, 249201)] == ['0.500000000', '0.501394146', '0.501534157', '0.501856693']
    for n in range(1, 3000, 7):
        v = Q(1, 2) + Q(n, 1 << 27)
        assert 0 <= Q(MG.bound(n, 1 << 26)) - v < Q(1, 10 ** 9)
