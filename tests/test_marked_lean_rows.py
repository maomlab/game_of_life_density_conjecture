"""The rows inside the blocks (GolDensity/StripTiesRows.lean): the modules that csrc/marked_lean.c writes, read back, hold exactly the rows of the tables that it wrote before (.vedge, .vsil).
Needs a finished export with both: env MARKED_LEAN_WORK=PREFIX of the work files (with .vedge), e.g. runs/lean-ties/nd90/w on scratch."""
import os
import re
import subprocess

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.environ.get('MARKED_LEAN_WORK', '/scratch/maom_root/maom/maom/gol-density/runs/lean-ties/nd90/w')


def literal(x):
    """a number of a block: a raw literal, which saves 96 bytes a vertex in the compiled module"""
    assert x.startswith('nat_lit 0x'), x[:20]
    return int(x[8:], 16)


@pytest.mark.skipif(not os.path.exists(WORK + '.vedge') or not os.path.exists(os.path.join(ROOT, 'bin', 'marked_lean')), reason='no finished export here')
@pytest.mark.parametrize('first', [0, 60, 'last'])
def test_rows_in_the_blocks_are_those_of_the_tables(tmp_path, first):
    size, per = 1024, 8
    deg = np.fromfile(WORK + '.vdeg', dtype=np.uint16).astype(np.int64)
    at, nv = np.concatenate([[0], np.cumsum(deg)]), len(deg)
    edge, sil = np.memmap(WORK + '.vedge', dtype=np.uint64, mode='r'), np.memmap(WORK + '.vsil', dtype=np.uint32, mode='r').reshape(-1, 4)
    k = (nv - 1) // (size * per) if first == 'last' else first
    subprocess.run([os.path.join(ROOT, 'bin', 'marked_lean'), WORK, 'rows', 'T', str(tmp_path), str(k), str(k + 1), str(size), str(per)], check=True)
    text = (tmp_path / f'StripTV{k}.lean').read_text()
    lists = re.findall(r'def T_R(\d+) : List ℕ := \[(.*?)\]', text)
    lo, hi = k * size * per, min(nv, (k + 1) * size * per)
    assert [int(a) for a, _ in lists] == list(range(lo, hi, size))
    rows = [literal(x) for _, b in lists for x in b.split(', ')]
    assert len(rows) == hi - lo
    for i, r in zip(range(lo, hi), rows):
        n = r & 65535
        f = [r >> 16 + 44 * t & (1 << 44) - 1 for t in range(n + 4)]
        assert r >> 16 + 44 * (n + 4) == 0 and n == deg[i]
        assert f[:n] == edge[at[i]:at[i + 1]].tolist() and [x >> 12 for x in f[n:]] == sil[i].tolist() and all(x & 4095 == 0 for x in f[n:])
    assert f'WUpTo T TX {lo}) : MPack.WUpTo T TX {hi} :=' in text and text.count('(m := ') == len(lists)


@pytest.mark.skipif(not os.path.exists(WORK + '.vedge') or not os.path.exists(os.path.join(ROOT, 'bin', 'marked_lean')), reason='no finished export here')
def test_the_first_vertices_get_the_first_numbers(tmp_path):
    """FRONT=1, as from 2^28 vertices on: Lean's table of the first vertices has 28 bits.  The same vertices, potentials and rows in another order (one minute)."""
    for e in ('lgt', 'linf', 'lkind', 'lpay', 'lphi', 'lqt', 'ltab', 'lwm'):
        os.symlink(f'{WORK}.{e}', tmp_path / f'w.{e}')
    exe, w = os.path.join(ROOT, 'bin', 'marked_lean'), str(tmp_path / 'w')
    subprocess.run([exe, w, '24', '3000'], check=True, env=dict(os.environ, ROWS='1', FRONT='1'))
    rd = lambda p, e, t: np.fromfile(f'{p}.{e}', dtype=t)      # noqa: E731
    k0, h0, f0 = rd(WORK, 'vkey', np.uint64), rd(WORK, 'vh', np.int64), rd(WORK, 'vfst', np.uint32)
    k, h, f, nf = rd(w, 'vkey', np.uint64), rd(w, 'vh', np.int64), rd(w, 'vfst', np.uint32), int(rd(w, 'vnf', np.int64)[0])
    o = np.argsort(k)
    assert (k[o] == k0).all() and (h[o] == h0).all() and nf < f0.max() and f.max() == nf - 1
    assert (k[f[f0 > 0]] == k0[f0[f0 > 0]]).all()
    deg = rd(WORK, 'vdeg', np.uint16).astype(np.int64)
    at, edge = np.concatenate([[0], np.cumsum(deg)]), np.memmap(WORK + '.vedge', dtype=np.uint64, mode='r')
    last = (len(k) - 1) // 8192
    for b in (0, last):
        subprocess.run([exe, w, 'rows', 'T', str(tmp_path), str(b), str(b + 1), '1024', '8'], check=True)
        for a, text in re.findall(r'def T_R(\d+) : List ℕ := \[(.*?)\]', (tmp_path / f'StripTV{b}.lean').read_text()):
            for i, r in enumerate((literal(x) for x in text.split(', ')), int(a)):
                y, i0 = [r >> 16 + 44 * t & (1 << 44) - 1 for t in range(r & 65535)], int(np.searchsorted(k0, k[i]))
                assert [(int(k[t >> 12]), t & 4095) for t in y] == [(int(k0[int(t) >> 12]), int(t) & 4095) for t in edge[at[i0]:at[i0 + 1]]]


@pytest.mark.skipif(not os.path.exists(WORK + '.vedge') or not os.path.exists(os.path.join(ROOT, 'bin', 'marked_lean')), reason='no finished export here')
@pytest.mark.parametrize('known', [1.0, 0.9])
def test_a_start_is_only_a_hint(tmp_path, known):
    """START: potentials that are right need one sweep and come out as they are; where some are missing the search fills them in, and where they are wrong the result is still a set of potentials (the program tests every step)"""
    for e in ('lgt', 'linf', 'lkind', 'lpay', 'lphi', 'lqt', 'ltab', 'lwm'):
        os.symlink(f'{WORK}.{e}', tmp_path / f'w.{e}')
    w, rng = str(tmp_path / 'w'), np.random.default_rng(3)
    k0, h0 = np.fromfile(WORK + '.vkey', dtype=np.uint64).astype(np.int64), np.fromfile(WORK + '.vh', dtype=np.int64)
    a, b, have = k0 >> 25, k0 & 0x1FFFFFF, rng.random(len(k0)) < known
    turn = rng.random(len(k0)) < 0.5                         # either order of the two states
    key, h = np.where(turn, a << 25 | b, b << 25 | a), -h0
    if known < 1:
        h = h + np.where(rng.random(len(h)) < 1e-4, rng.integers(0, 1 << 20, len(h)), 0)
    np.stack([key, h], axis=1)[have].tofile(tmp_path / 'start')
    r = subprocess.run([os.path.join(ROOT, 'bin', 'marked_lean'), w, '24', '3000'], check=True, env=dict(os.environ, ROWS='1', START=str(tmp_path / 'start')), stderr=subprocess.PIPE, text=True).stderr
    assert f'start given for {int(have.sum())} vertices' in r
    assert np.array_equal(np.fromfile(w + '.vkey', dtype=np.uint64).astype(np.int64), k0)
    if known == 1:
        assert 'potentials after 1 sweeps' in r and np.array_equal(np.fromfile(w + '.vh', dtype=np.int64), h0)
