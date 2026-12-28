"""search/marked_loop.py after an interruption: it goes on after the last solved round, although the points before the last two are deleted (no card: the solver and the splitter are replaced)."""
import os
import sys

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'search'))


def test_goes_on_after_the_last_solved_round(tmp_path, monkeypatch):
    import marked_loop as ML
    D, solved = str(tmp_path / 'loop'), []

    def build(T, wl, g, cap):
        np.array([1, 10], dtype=np.int64).tofile(g + '.meta')

    class Done:
        returncode, stdout = 0, 'eta = 0.01 (dual 0.01)\n'

    def run(cmd, **kw):
        if cmd[1].endswith('marked_split.py'):
            assert os.path.exists(cmd[4])                    # the point that is split
            np.savez(cmd[5], tab=np.zeros((2, 64)))
        else:
            r = int(os.path.basename(cmd[3])[1:-4])
            if r == stop_at[0]:
                raise KeyboardInterrupt                      # the job ends while round r is solved
            assert r == 0 or os.path.exists(kw['env']['WARM'])
            solved.append(r)
            np.savez(cmd[3], eta=0.01, dual=0.01)
        return Done()
    monkeypatch.setattr(ML.MG, 'window_bits', lambda s: None)
    monkeypatch.setattr(ML.MG, 'build', build)
    monkeypatch.setattr(ML.subprocess, 'run', run)
    monkeypatch.delenv('PRUNE', raising=False)
    monkeypatch.delenv('GPU_LOCK', raising=False)
    table, stop_at = str(tmp_path / 'table.npz'), [5]
    np.savez(table, tab=np.zeros((2, 64)))
    try:
        ML.main(D, 'all', table, 6)
    except KeyboardInterrupt:
        pass
    assert solved == [0, 1, 2, 3, 4] and not os.path.exists(f'{D}/p1.npz')
    stop_at[0] = None
    assert ML.main(D, 'all', table, 6) == 6
    assert solved == [0, 1, 2, 3, 4, 5, 6]
