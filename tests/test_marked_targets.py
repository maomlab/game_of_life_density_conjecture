"""Graphs without a file of targets (csrc/marked_target.h, build with NODST=1): the targets worked out are the stored ones, on the host and on the card, and every program that read them gives the same."""
import os
import subprocess
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
torch = pytest.importorskip('torch')
from test_marked_strips import gpu, problem   # noqa: E402, F401


def two(problem, name, folder, monkeypatch):   # noqa: F811
    """the same graph with and without the file"""
    import marked_graph as MG
    T, wl = problem[2][name][0], problem[1]
    a, b = str(folder / 'a'), str(folder / 'b')
    MG.build_pruned(T, wl, a, 22)
    monkeypatch.setenv('NODST', '1')
    with open(b + '.dst', 'wb') as f:                       # left by a start that was cut off: it goes
        f.write(b'old')
    MG.build_pruned(T, wl, b, 22)
    monkeypatch.setenv('LEAN_ROWS', '1')                    # a builder that does not keep them in memory either
    MG.build_pruned(T, wl, b + 'l', 22)
    monkeypatch.delenv('NODST')
    MG.build_pruned(T, wl, b + 'm', 22)
    monkeypatch.delenv('LEAN_ROWS')
    for g in (b, b + 'l', b + 'm'):
        for e in ('c', 'key', 'deg', 'blk', 'meta') + (('dst',) if g == b + 'm' else ()):
            assert open(f'{a}.{e}', 'rb').read() == open(f'{g}.{e}', 'rb').read()
    assert os.path.exists(a + '.dst') and not os.path.exists(b + '.dst')
    return MG, T, a, b


@pytest.mark.parametrize('name', ['words', 'longer', 'drop'])
def test_targets_on_the_host(problem, name, tmp_path, monkeypatch):   # noqa: F811
    MG, T, a, b = two(problem, name, tmp_path, monkeypatch)
    want = np.fromfile(a + '.dst', dtype=np.int32)
    ed, d = MG.load(a), MG.view(b)['dst']
    assert np.array_equal(ed['dst'], want) and np.array_equal(MG.load(b)['dst'], want) and np.array_equal(MG.view(a)['dst'], want)
    assert name != 'drop' or (ed['blk'] >> 30).any()         # silent steps are among them
    e = np.random.default_rng(2).integers(0, len(want), 5000)
    assert len(d) == len(want) and np.array_equal(d[e], want[e]) and np.array_equal(MG.pick(d, e), want[e]) and np.array_equal(d[np.sort(e)], want[np.sort(e)])
    for x, y in ((0, 1), (0, len(want)), (17, 4711), (len(want) - 3, len(want)), (5, 5)):
        assert np.array_equal(d[x:y], want[x:y])


def test_wrong_order_is_seen(problem, tmp_path, monkeypatch):   # noqa: F811
    MG, T, a, b = two(problem, 'words', tmp_path, monkeypatch)
    key = np.fromfile(b + '.key', dtype=np.uint64)
    key[[3, 4]] = key[[4, 3]]
    key.tofile(b + '.key')
    with pytest.raises(AssertionError):
        MG.view(b)
    np.delete(np.fromfile(a + '.key', dtype=np.uint64), 7).tofile(b + '.key')        # a target that is not there
    for e, t in (('deg', np.uint16), ('blk', np.uint32)):
        np.delete(np.fromfile(f'{a}.{e}', dtype=t), 7).tofile(f'{b}.{e}')
    deg = np.fromfile(a + '.deg', dtype=np.uint16).astype(np.int64)
    np.delete(np.fromfile(a + '.c', dtype=np.uint8), np.arange(deg[:7].sum(), deg[:8].sum())).tofile(b + '.c')
    with pytest.raises(AssertionError):
        MG.load(b)


@pytest.mark.parametrize('name', ['words', 'drop'])
def test_masses_of_states(problem, name, tmp_path, monkeypatch):   # noqa: F811
    """csrc/marked_defect.c, with multipliers and with labels"""
    MG, T, a, b = two(problem, name, tmp_path, monkeypatch)
    n, rng, got = os.path.getsize(a + '.c'), np.random.default_rng(3), []
    MG.write_lists(str(tmp_path / 'mu'), np.sort(rng.choice(n, n // 5, replace=False)), rng.random(n // 5).astype(np.float32))
    rng.integers(0, 3, 64 * len(T['tab'])).astype(np.uint8).tofile(tmp_path / 'lab')
    for g in (a, b):
        subprocess.run([MG.binary('marked_defect'), g, str(tmp_path / 'mu'), g + '_m'], check=True)
        subprocess.run([MG.binary('marked_defect'), g, str(tmp_path / 'lab'), g + '_n', 'count'], check=True)
        got.append([open(g + x, 'rb').read() for x in ('_m.ctx', '_m.m', '_n')])
    assert got[0] == got[1] and all(len(x) for x in got[0])


@gpu
@pytest.mark.parametrize('name', ['words', 'drop'])
def test_targets_on_the_card(problem, name, tmp_path, monkeypatch):   # noqa: F811
    """pass by pass with keys on the card and with the pieces, with vertices taken away, and the lists of targets that a solve asks for"""
    MG, T, a, b = two(problem, name, tmp_path, monkeypatch)
    import marked_work as MW
    A, B = MW.Full(a, piece=500), MW.Full(b, piece=500)
    assert B.dst is None and len(B.pieces) > 3
    alive = torch.as_tensor(np.random.default_rng(5).random(A.nv) < 0.9)
    for slices in (False, True):
        for on in (None, alive):
            for F in (A, B):
                F.only(on)
                F.slices = slices
            n = 0
            for (q, rows, c, d), (_, _, c2, d2) in zip(A.through(), B.through()):
                assert torch.equal(c, c2) and torch.equal(d, d2)
                n += len(d)
            assert n == A.N
    e = np.random.default_rng(6).integers(0, A.N, 500)
    assert np.array_equal(A.targets(e), B.targets(e))
    A.detach(), B.detach()


@gpu
def test_a_solve_without_the_file(problem, tmp_path, monkeypatch):   # noqa: F811
    """search/marked_rowgen.py from the same start on both: the same numbers"""
    MG, T, a, b = two(problem, 'words', tmp_path, monkeypatch)
    import marked_lp as ML
    import marked_rowgen as RG
    import marked_work as MW
    from test_marked_rowgen import solved
    op, out = ML.MarkedOp(MG.load(a), T, verbose=False), []
    solved(op, T, str(tmp_path / 'rough.npz'), 300)
    del op
    for g in (a, b):
        F = MW.Full(g, piece=1000)
        pt = RG.lift(F, T, str(tmp_path / 'rough.npz'), a)
        r, top = RG.solve(F, T, pt, 0.3, [500, 500], 12e9, 10 ** 9, 1e-7, looks=1, bad=1e-3)
        out.append((pt.eta, r.dual_obj, top, pt.h, pt.e, pt.mu))
        F.detach()
    assert all(np.array_equal(x, y) for x, y in zip(*out)), (out[0][:3], out[1][:3])
