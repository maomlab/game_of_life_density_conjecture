"""csrc/marked_check.c with FOLD=1 (a strip and the same strip upside down are one vertex) against the whole graph: the same blocks go in every round and the same least eta is accepted, on random weights that are
the same upside down; and search/marked_check.py refuses weights that are not (no card)."""
import os
import re
import subprocess
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]

from test_marked_strips import problem, window_set   # noqa: E402, F401


def upside(v, columns):
    """rows 0, 1, 2 of every column (3 bits each) in the other order"""
    return sum((v >> 3 * i + 2 & 1) << 3 * i | (v >> 3 * i + 1 & 1) << 3 * i + 1 | (v >> 3 * i & 1) << 3 * i + 2 for i in range(columns))


@pytest.mark.parametrize('ties', [False, True])
def test_folded_and_whole_graph_say_the_same(problem, tmp_path, ties):   # noqa: F811
    import marked_check as MC
    T, w = {k: np.asarray(v) for k, v in problem[2]['drop'][0].items()}, str(tmp_path / 'w')
    K, silent, rng = len(T['tab']), (T['last'] >> 20 & 1) == 1, np.random.default_rng(11 + ties)
    let = np.flatnonzero(np.asarray(problem[1]))
    code = sum((let >> (6 * (2 - c)) & 7) << (3 * c) | (let >> (6 * (2 - c)) + 3 & 7) << (3 * c + 9) for c in range(3))
    win = np.zeros(1 << 18, dtype=np.uint8)
    win[code] = 1
    assert (win[upside(np.arange(1 << 18), 6)] == win).all()
    np.concatenate([[K], T['tab'].ravel()]).astype(np.int32).tofile(w + '.tab')
    silent.astype(np.uint8).tofile(w + '.sil'), MC.letters_behind(T['tab'], silent).astype(np.int32).tofile(w + '.inf'), win.tofile(w + '.win')
    rng.integers(-3, 4, 64 * K).astype(np.int64).tofile(w + '.phi')
    even = lambda v, n: v + v[upside(np.arange(len(v)), n)]          # noqa: E731
    wt = even(rng.integers(-2, 3, 1 << 27), 9)
    psi, mir = even(rng.integers(-1, 2, 1 << 21), 7), even(rng.integers(-1, 2, 1 << 24), 8)
    if ties:
        psi.astype(np.int64).tofile(w + '.psi'), mir.astype(np.int64).tofile(w + '.mir')
    assert MC.same_upside_down(wt, psi, mir) and MC.same_upside_down(wt, None, None)
    for v in (wt, psi, mir):                                         # one number changed at a place that is not its own image
        v[5 << 3] += 1
        assert upside(np.array([5 << 3]), 9)[0] == 5 << 3
        v[1] += 1
        assert not MC.same_upside_down(wt, psi, mir)
        v[1] -= 1
    exe = str(tmp_path / 'check')
    subprocess.run(['gcc', '-O2', '-march=x86-64-v3', '-fopenmp', '-w', '-o', exe, os.path.join(ROOT, 'csrc', 'marked_check.c')], check=True)

    def run(eta, fold, store='1'):
        (wt - eta).astype(np.int64).tofile(w + '.wt')
        r = subprocess.run([exe, w, '22', '600'], env=dict(os.environ, STORE=store, FOLD=fold, LOST=w + '.lost'), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        rounds = [re.findall(r'round \d+|\d+ blocks with all images, \d+ without', x) for x in r.stderr.splitlines() if 'blocks with' in x]
        size = [int(x) for x in re.findall(r'round 0: (\d+) vertices, (\d+) steps', r.stderr)[0]]
        return (r.returncode, rounds, open(w + '.lost', 'rb').read()), size
    lo, hi = -8, 24
    first, whole = run(hi, '0')
    assert first[0] == 0 and len(first[1]) >= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if run(mid, '0')[0][0] == 0 else (mid, hi)
    assert lo > -8
    for eta, code in ((hi, 0), (lo, 1)):
        a, b, c = run(eta, '0')[0], run(eta, '1'), run(eta, '1', '0')
        assert a[0] == code and b[0] == a and c == b
    assert all(0.5 <= n / m < 0.6 for n, m in zip(b[1], whole)), (b[1], whole)
