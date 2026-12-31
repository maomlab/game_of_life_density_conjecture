"""csrc/marked_check.c with CLOSED=1 (every allowed step needs its inequality) and its one-pass mode `list` (paper/allperiod_05_code_potentials_roadmap, N.1), on random weights: folded and not say the same, the list
that one writes is accepted by the other in one piece and in parts, and one changed number, a vertex less or a start less is refused (no card)."""
import os
import re
import subprocess
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]

from test_marked_check_fold import upside   # noqa: E402
from test_marked_strips import problem, window_set   # noqa: E402, F401


LEAST = 99


def test_closed_and_one_pass(problem, tmp_path):   # noqa: F811
    import marked_check as MC
    T, w = {k: np.asarray(v) for k, v in problem[2]['drop'][0].items()}, str(tmp_path / 'w')
    K, silent, rng = len(T['tab']), (T['last'] >> 20 & 1) == 1, np.random.default_rng(5)
    let = np.flatnonzero(np.asarray(problem[1]))
    win = np.zeros(1 << 18, dtype=np.uint8)
    win[sum((let >> (6 * (2 - c)) & 7) << (3 * c) | (let >> (6 * (2 - c)) + 3 & 7) << (3 * c + 9) for c in range(3))] = 1
    np.concatenate([[K], T['tab'].ravel()]).astype(np.int32).tofile(w + '.tab')
    silent.astype(np.uint8).tofile(w + '.sil'), MC.letters_behind(T['tab'], silent).astype(np.int32).tofile(w + '.inf'), win.tofile(w + '.win')
    rng.integers(-3, 4, 64 * K).astype(np.int64).tofile(w + '.phi')
    wt = rng.integers(-2, 3, 1 << 27)
    wt += wt[upside(np.arange(1 << 27), 9)]
    exe = str(tmp_path / 'check')
    subprocess.run(['gcc', '-O2', '-march=x86-64-v3', '-fopenmp', '-w', '-o', exe, os.path.join(ROOT, 'csrc', 'marked_check.c')], check=True)

    def run(*args, **env):
        r = subprocess.run([exe, w, *map(str, args)], env={**os.environ, **env}, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        return r.returncode, r.stdout

    def closed(eta, fold):
        (wt - eta).astype(np.int64).tofile(w + '.wt')
        return run(22, 400, CLOSED='1', FOLD=fold, LIST=w + fold)
    lo, hi = -8, 24
    for eta in (LEAST, LEAST - 1):                           # known for this seed, which saves the search (a file of 1 GB for every eta); it is searched for if that is no longer so
        lo, hi = (lo, eta) if closed(eta, '1')[0] == 0 else (eta, hi)
    assert hi < 24 or closed(hi, '1')[0] == 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if closed(mid, '1')[0] == 0 else (mid, hi)
    assert lo > -8 and closed(lo, '0')[0] == 1
    print('least eta', hi)
    whole, half = closed(hi, '0'), closed(hi, '1')           # the weights on the disk are those of hi from here on
    assert whole[0] == half[0] == 0
    key, val = np.fromfile(w + '1.lkey', dtype=np.uint64), np.fromfile(w + '1.lval', dtype=np.int64)
    both, k, q = np.fromfile(w + '0.lkey', dtype=np.uint64), key >> np.uint64(25), key & np.uint64(0x1FFFFFF)
    assert (k <= q).all() and np.array_equal(both, np.unique(np.concatenate([key, q << np.uint64(25) | k])))
    steps = [int(re.search(r'(\d+) steps', x[1]).group(1)) for x in (whole, half)]
    assert run('list', w + '1', FOLD='1')[0] == 0 and run('list', w + '0', FOLD='0')[0] == 0
    parts = [run('list', w + '1', i, 3, FOLD='1') for i in range(3)]
    assert [p[0] for p in parts] == [0, 0, 0] and sum(int(re.search(r'(\d+) steps', p[1]).group(1)) for p in parts) == steps[1]

    def changed(a, b, **env):
        a.tofile(w + 'x.lkey'), b.tofile(w + 'x.lval')
        return run('list', w + 'x', FOLD='1', **env)[0]
    assert changed(key, val) == 0 and changed(key, val + 7) == 0
    tight = np.flatnonzero(val > val.min())                   # its value was raised by a step into it: one less and that step fails
    for i in rng.choice(tight, 3, replace=False):
        b = val.copy()
        b[i] -= 1
        assert changed(key, b) == 1, i
        assert changed(np.delete(key, i), np.delete(val, i)) == 1, i
    a = key.copy()
    a[[3, 4]] = a[[4, 3]]
    assert changed(a, val) == 2                              # not sorted
    (wt - lo).astype(np.int64).tofile(w + '.wt')
    assert run('list', w + '1', FOLD='1')[0] == 1            # the weights of a smaller eta


def test_blocks_that_go(problem, tmp_path):   # noqa: F811
    """the pruning of the graph (csrc/marked_build.c, .gone) and the independent check name the same blocks in the same rounds"""
    import marked_check as MC
    import marked_graph as MG
    import marked_lean_close as CL
    T, wl, w = {k: np.asarray(v) for k, v in problem[2]['drop'][0].items()}, np.asarray(problem[1]).astype(np.uint8), str(tmp_path / 'w')
    MG.build_pruned(T, wl, str(tmp_path / 'g'), 20)
    K, silent, let = len(T['tab']), (T['last'] >> 20 & 1) == 1, np.flatnonzero(wl)
    win = np.zeros(1 << 18, dtype=np.uint8)
    win[sum((let >> (6 * (2 - c)) & 7) << (3 * c) | (let >> (6 * (2 - c)) + 3 & 7) << (3 * c + 9) for c in range(3))] = 1
    np.concatenate([[K], T['tab'].ravel()]).astype(np.int32).tofile(w + '.tab')
    silent.astype(np.uint8).tofile(w + '.sil'), MC.letters_behind(T['tab'], silent).astype(np.int32).tofile(w + '.inf'), win.tofile(w + '.win')
    np.zeros(64 * K, dtype=np.int64).tofile(w + '.phi'), np.zeros(1 << 27, dtype=np.int64).tofile(w + '.wt')
    exe = str(tmp_path / 'check')
    subprocess.run(['gcc', '-O2', '-march=x86-64-v3', '-fopenmp', '-w', '-o', exe, os.path.join(ROOT, 'csrc', 'marked_check.c')], check=True)
    r = subprocess.run([exe, w, '22', '0'], env={**os.environ, 'LOST': w + '.lost'}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert r.returncode == 3, r.stdout
    a, b = CL.read_list(str(tmp_path / 'g.gone')), np.sort(np.fromfile(w + '.lost', dtype=np.uint32))
    print('blocks that go, by round:', np.bincount(b >> 27))
    assert len(b) > 100 and np.array_equal(np.sort(a), b)
