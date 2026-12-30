"""Weights for the blocks that the checker's pruning takes out (search/marked_lean_close.py): with them no cycle of the whole step graph is positive, even if every step of such a block gains 1."""
import os
import subprocess
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]
from test_marked_strips import problem   # noqa: E402, F401


def rows(ed):
    """source, target and block (as marked_check.py names it, -1: a silent step) of every row"""
    import marked_check as MC
    w = np.arange(1 << 18)
    x, y = [(w >> 12) >> s & 7 | ((w >> 6) >> s & 7) << 3 | (w >> s & 7) << 6 for s in (0, 3)]
    n = np.array([bin(i).count('1') for i in range(512)])[y & ~16]
    own = ((n == 3) | ((y >> 4 & 1 == 1) & (n == 2))) ^ (x >> 4 & 1 == 1)
    src = np.repeat(np.arange(len(ed['key'])), ed['deg'])
    c, blk, key = ed['c'].astype(np.int64), ed['blk'][src].astype(np.int64), ed['key'][src]
    silent = ((blk >> 30 & c >> 6 | blk >> 31 & c >> 7) & 1) > 0
    o = own[((key >> np.uint64(50)).astype(np.int64) & 0x3FFF) << 6 | (c & 63)].astype(np.int64)
    code = (blk & 0x3FFFFFFF) << 3 | (c >> 6 & 1) | o << 1 | (c >> 7) << 2
    return src, ed['dst'].astype(np.int64) & 0x7FFFFFFF, np.where(silent, -1, MC.block_of(code))


def test_no_positive_cycle_with_the_weights(problem, tmp_path):   # noqa: F811
    import marked_check as MC
    import marked_graph as MG
    import marked_lean_close as LC
    T = {k: np.asarray(v) for k, v in problem[2]['drop'][0].items()}
    g, w = str(tmp_path / 'g'), str(tmp_path / 'w')
    MG.build(T, problem[1], g, 22)
    src, dst, block = rows(MG.load(g))
    # what search/marked_check.py writes for its program; phi and the weights do not matter for the pruning
    K, bits, silent = len(T['tab']), np.asarray(problem[1]), (T['last'] >> 20 & 1) == 1
    seen = np.unique(block[block >= 0])
    win = np.zeros(1 << 18, dtype=np.uint8)
    for q in MC.D4:
        b = LC.act(q, seen)
        win[b & 0x3FFFF] = win[b >> 9] = 1
    np.concatenate([[K], T['tab'].ravel()]).astype(np.int32).tofile(w + '.tab')
    silent.astype(np.uint8).tofile(w + '.sil'), MC.letters_behind(T['tab'], silent).astype(np.int32).tofile(w + '.inf'), win.tofile(w + '.win')
    np.zeros(1 << 27, dtype=np.int64).tofile(w + '.wt'), np.zeros(64 * K, dtype=np.int64).tofile(w + '.phi')
    exe = str(tmp_path / 'check')
    subprocess.run(['gcc', '-O2', '-march=x86-64-v3', '-fopenmp', '-o', exe, os.path.join(ROOT, 'csrc', 'marked_check.c')], check=True)
    r = subprocess.run([exe, w, '20', '0'], env=dict(os.environ, LOST=w + '.lost'), stderr=subprocess.PIPE, text=True)
    assert r.returncode == 3, r.stderr                       # no sweeps: nothing is shown
    x = np.fromfile(w + '.lost', dtype=np.uint32)
    lost, rnd = (x & 0x7FFFFFF).astype(np.int64), (x >> 27).astype(np.int8)
    assert len(lost) and rnd.max() >= 1
    b, f = LC.close(lost, rnd, [2048, 64, 4, 1], 1)
    val = np.zeros(1 << 27, dtype=np.int64)
    val[b] = f
    assert (sum(val[LC.act(q, b)] for q in MC.D4) == 0).all() and np.isin(LC.act(MC.FLIP, b), b).all() and (val[LC.act(MC.FLIP, b)] == f).all()
    gone = np.zeros(1 << 27, dtype=bool)
    gone[b] = True
    wt = np.where(block >= 0, val[block] + gone[block], 0)
    h = np.zeros(int(max(src.max(), dst.max())) + 1, dtype=np.int64)
    for _ in range(3000):
        new = h.copy()
        np.maximum.at(new, src, wt + h[dst])
        if (new == h).all():
            break
        h = new
    assert (new == h).all(), 'a positive cycle'
    h, steps = np.zeros(len(h), dtype=np.int64), 0           # without the weights the same steps have one
    for _ in range(3000):
        np.maximum.at(h, src, (block >= 0) * gone[block] + h[dst])
    assert h.max() > 1000
    del bits, steps


def test_the_weights_go_on_top_of_the_certificate():
    """Certificates at 0 on 70 074 windows (2026-12-30): f is not 0 on some of the pruned blocks."""
    import marked_check as MC
    import marked_lean_close as LC
    images = lambda b: np.unique(np.stack([LC.act(q, np.atleast_1d(b)) for q in MC.D4]).ravel())   # noqa: E731
    one, two = 0b000010001 | 0b010000100 << 9 | 0b110000001 << 18, 0b000000111 | 0b001000100 << 9 | 0b010000010 << 18
    a, b = images(one), images(two)
    assert len(a) == len(b) == 8 and not np.isin(a, b).any()
    win = np.zeros(1 << 18, dtype=bool)
    for c in (a, b):
        win[c & 0x3FFFF] = win[c >> 9] = True

    def code(c):
        """the certificate's number of a block, the inverse of block_of"""
        o = np.zeros_like(c)
        for i in range(3):
            x, y, z = (c >> 3 * i) & 7, (c >> 9 + 3 * i) & 7, (c >> 18 + 3 * i) & 7
            o |= (x | y << 3) << (9 + 6 * (2 - i)) | (x ^ z) << (3 * (2 - i))
        return o
    assert (MC.block_of(code(a)) == a).all()

    def f_of(orbit, k):
        """k and -k on two pairs of an orbit, the same on a block and its flip"""
        f = np.zeros(8, dtype=np.int64)
        p = np.searchsorted(orbit, LC.act(MC.FLIP, orbit))
        i = 0
        j = [n for n in range(8) if n not in (i, p[i])][0]
        f[[i, p[i]]], f[[j, p[j]]] = k, -k
        assert f.sum() == 0 and (f[p] == f).all()
        return f
    fa, fb, more = f_of(a, 5), f_of(b, 7), f_of(a, 1000)
    Z = dict(codes=code(np.concatenate([a, b])), F=np.concatenate([fa, fb]), theta=np.zeros(1, dtype=np.int64), pairs=np.zeros(1, dtype=np.int64))
    w0, *_ = MC.weights(win, Z, 1, 0, 1)
    w1, *_ = MC.weights(win, dict(Z, more=a, more_f=more), 1, 0, 1)
    assert (w1[a] - w0[a] == more).all() and (w1[b] == w0[b]).all()
    d = w1 - w0
    d[a] = 0
    assert not d.any()
