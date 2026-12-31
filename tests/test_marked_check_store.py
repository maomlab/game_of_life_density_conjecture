"""csrc/marked_check.c with STORE=1 (every step kept) against the path through the hash table: the same graph, rounds and lost blocks, and the same least eta that is accepted (no card)."""
import os
import re
import subprocess
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'search'), os.path.join(ROOT, 'tests')]

from test_marked_strips import problem, window_set   # noqa: E402, F401


def test_both_paths_say_the_same(problem, tmp_path):   # noqa: F811
    import marked_check as MC
    T, w = {k: np.asarray(v) for k, v in problem[2]['drop'][0].items()}, str(tmp_path / 'w')
    K, silent, rng = len(T['tab']), (T['last'] >> 20 & 1) == 1, np.random.default_rng(7)
    let = np.flatnonzero(np.asarray(problem[1]))             # windows by the letters of three columns -> x | y << 9
    win = np.zeros(1 << 18, dtype=np.uint8)
    win[sum((let >> (6 * (2 - c)) & 7) << (3 * c) | (let >> (6 * (2 - c)) + 3 & 7) << (3 * c + 9) for c in range(3))] = 1
    np.concatenate([[K], T['tab'].ravel()]).astype(np.int32).tofile(w + '.tab')
    silent.astype(np.uint8).tofile(w + '.sil'), MC.letters_behind(T['tab'], silent).astype(np.int32).tofile(w + '.inf'), win.tofile(w + '.win')
    rng.integers(-3, 4, 64 * K).astype(np.int64).tofile(w + '.phi')
    wt = rng.integers(-4, 5, 1 << 27)
    exe = str(tmp_path / 'check')
    subprocess.run(['gcc', '-O2', '-march=x86-64-v3', '-fopenmp', '-o', exe, os.path.join(ROOT, 'csrc', 'marked_check.c')], check=True)

    def run(eta, store, **more):
        (wt - eta).astype(np.int64).tofile(w + '.wt')
        r = subprocess.run([exe, w, '22', '600'], env=dict(os.environ, STORE=store, LOST=w + '.lost', **more), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        assert ('not kept' in r.stderr) == bool(more)
        rounds = [re.sub(r' \(\d+s\)', '', x) for x in r.stderr.splitlines() if 'steps' in x and 'kept' not in x]
        return r.returncode, rounds, open(w + '.lost', 'rb').read(), re.findall(r'HOLDS: \d+ vertices, \d+ steps', r.stdout)
    lo, hi = -5, 12                                          # refused, accepted
    first = run(hi, '0')
    assert first[0] == 0 and len(first[1]) >= 2 and first[3], first[1]
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if run(mid, '0')[0] == 0 else (mid, hi)
    assert lo > -5
    good, bad = run(hi, '0'), run(lo, '0')
    assert good[0] == 0 and bad[0] == 1
    assert run(hi, '1') == good and run(lo, '1') == bad
    assert run(hi, '1', STORE_GB='0.0001') == good           # no room to keep the steps
    assert good[1] == first[1] and good[2] == first[2]
