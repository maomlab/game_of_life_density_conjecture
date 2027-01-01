"""search/marked_loop.py after an interruption: it goes on after the last solved round, although the points before the last two are deleted (no card: the solver and the splitter are replaced)."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'search'))


def test_goes_on_after_the_last_solved_round(tmp_path, monkeypatch):
    import marked_loop as ML
    D, solved = str(tmp_path / 'loop'), []

    def build(T, wl, g, cap):
        np.array([1, 10], dtype=np.int64).tofile(g + '.meta')

    class Done:
        returncode = 0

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
            kw['stdout'].write('eta = 0.01 (dual 0.01)\n')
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


def test_budget_of_hours_over_the_jobs_of_a_chain(tmp_path, monkeypatch):
    import marked_grow as MW
    out, clock, asked = str(tmp_path), [0.0], []

    def loop(D, sector, table, rounds):
        asked.append(rounds)
        clock[0] += 3600                                     # a round takes an hour
        np.savez(f'{D}/p{rounds}.npz', eta=0.01, dual=0.01 if rounds < 9 else 1e-9)
        return rounds
    np.savez(f'{out}/p0.npz', eta=0.01, dual=0.01)
    monkeypatch.setattr(MW.LOOP, 'main', loop)
    monkeypatch.setattr(MW.time, 'time', lambda: clock[0])
    monkeypatch.setenv('HOURS', '3.5')
    monkeypatch.setenv('ROUNDS', '2')
    assert MW.grow(out, 'all') == 2 and asked == [1, 2]       # the first job ends after two rounds
    clock[0] += 1e6                                          # a wait in the queue does not count
    monkeypatch.setenv('ROUNDS', '50')
    assert MW.grow(out, 'all') in (4, 5) and asked[:4] == [1, 2, 3, 4]
    monkeypatch.setenv('HOURS', '100')
    monkeypatch.setenv('ETA_STOP', '0.02')
    n = len(asked)
    assert MW.grow(out, 'all') == asked[-1] and len(asked) == n          # the last round counts as closed now: no further round


def test_a_solve_that_has_not_settled_is_not_closed(monkeypatch):
    """70 074 windows, 2026-12-29: -0.0003 / -0.0001 with KKT 2e-4 and rows violated by 0.16 was taken for 0; the value was 0.0009"""
    import marked_loop as ML
    for f in ('ETA_STOP', 'KKT_STOP', 'WORST_STOP'):
        monkeypatch.delenv(f, raising=False)
    z = dict(eta=-0.0003, dual=-0.0001, kkt=2e-4, worst=0.16)
    assert ML.low(z) and not ML.closed(z) and not ML.closed({**z, 'kkt': 1e-6}) and not ML.closed({**z, 'worst': 0.0})
    assert ML.closed({**z, 'kkt': 1e-6, 'worst': 1e-7}) and not ML.closed(dict(eta=1e-4, dual=0.0, kkt=1e-7, worst=0.0))


def test_what_the_last_solves_are_asked(tmp_path, monkeypatch):
    """marked_grow.py with ROWGEN=1: at the value 0 a smaller tolerance, otherwise every row at an eta a little above both values, with more room until every row holds"""
    import marked_grow as MW
    for f in ('ETA_STOP', 'OVER', 'STEPS_LAST', 'TOL_LAST', 'OMEGA_MIN_FIX'):
        monkeypatch.delenv(f, raising=False)
    p, asked = str(tmp_path / 'p.npz'), []

    def run(prog, g, f, **env):
        asked.append(env)
        np.savez(f, worst=1e-3 if len(asked) < 2 else 1e-9, n=len(asked))
    monkeypatch.setattr(MW.MU, 'run', run)
    np.savez(p, eta=1e-9, dual=-1e-7)
    MW.last_point('g', p, str(tmp_path), str(tmp_path / 'a.npz'))
    assert len(asked) == 1 and 'FIX_ETA' not in asked[0] and int(np.load(tmp_path / 'a.npz')['n']) == 1
    np.savez(p, eta=0.0040, dual=0.0041)
    asked.clear()
    MW.last_point('g', p, str(tmp_path), str(tmp_path / 'b.npz'))
    v = [float(x['FIX_ETA']) for x in asked]
    assert len(v) == 2 and 0.0041 < v[0] < v[1] < 0.0045 and int(np.load(tmp_path / 'b.npz')['n']) == 2      # the first did not settle, the second did, no third
    assert all(float(x['OMEGA_MIN']) >= 1e-4 for x in asked)                                                  # without a floor the primal steps grew until the point drifted away (round 30)
    # cut off after the first attempt: it is not made again
    asked.clear()
    np.savez(tmp_path / 'point0.npz', worst=1e-3)
    os.remove(tmp_path / 'point1.npz') if os.path.exists(tmp_path / 'point1.npz') else None
    asked.append(None)
    MW.last_point('g', p, str(tmp_path), str(tmp_path / 'c.npz'))
    assert len(asked) == 2 and float(asked[1]['FIX_ETA']) == v[1]


def test_a_value_near_0_is_solved_on_first(tmp_path, monkeypatch):
    """unit 302 (2026-12-30) ended its loop at 0.0001 / 0.00004 with rows violated by 0.03: before a bound is asked for, the solve goes on; near 0 the room above the value is not a share of it"""
    import marked_grow as MW
    for f in ('ETA_STOP', 'OVER', 'STEPS_LAST', 'STEPS_ON', 'TOL_LAST', 'OMEGA_MIN_FIX', 'NEAR0', 'ROOM', 'KKT_STOP', 'WORST_STOP'):
        monkeypatch.delenv(f, raising=False)
    p, asked, after = str(tmp_path / 'p.npz'), [], []

    def run(prog, g, f, **env):
        asked.append(env)
        np.savez(env['STATE'], n=len(asked))
        np.savez(f, n=len(asked), **(after.pop(0) if after else dict(worst=1e-9)))
    monkeypatch.setattr(MW.MU, 'run', run)
    np.savez(p, eta=1.26e-4, dual=4e-5, kkt=1e-4, worst=3e-2)
    after.append(dict(eta=1e-7, dual=-1e-7, kkt=3e-6, worst=1e-4))
    MW.last_point('g', p, str(tmp_path), str(tmp_path / 'a.npz'))
    assert len(asked) == 1 and 'FIX_ETA' not in asked[0] and int(np.load(tmp_path / 'a.npz')['n']) == 1       # it was 0
    for f in ('on.npz', 'on.point.npz'):
        os.remove(tmp_path / f)
    asked.clear()
    after.append(dict(eta=1e-4, dual=9e-5, kkt=3e-6, worst=1e-4))
    MW.last_point('g', p, str(tmp_path), str(tmp_path / 'b.npz'))
    assert len(asked) == 2 and float(asked[1]['FIX_ETA']) == pytest.approx(2e-4) and asked[1]['WARM'].endswith('on.point.npz')
    # a job that was cut off after the first of the two does not make it again
    asked.clear()
    os.remove(tmp_path / 'point0.npz') if os.path.exists(tmp_path / 'point0.npz') else None
    MW.last_point('g', p, str(tmp_path), str(tmp_path / 'c.npz'))
    assert len(asked) == 1 and 'FIX_ETA' in asked[0]


def test_a_table_grown_elsewhere_is_round_one(tmp_path, monkeypatch):
    """marked_grow.py with TABLE: round 1 takes that table and the seed's point without a merge or a split, round 2 merges and splits again"""
    import marked_grow as MW
    import marked_loop as ML
    D, asked = str(tmp_path / 'grow'), []
    os.makedirs(D)
    for e in ('blk', 'c', 'deg', 'dst', 'key', 'last', 'tab', 'wl'):
        open(f'{D}/g0.{e}', 'w').close()
    np.array([1, 10], dtype=np.int64).tofile(f'{D}/g0.meta')
    np.savez(f'{D}/g0.table.npz', tab=np.zeros((2, 64)))
    np.savez(f'{D}/p0.npz', eta=0.01, dual=0.01)
    np.savez(tmp_path / 'grown.npz', tab=np.zeros((3, 64)), old=np.array([0, 1, 1]))
    MW.put_table(D, str(tmp_path / 'grown.npz'))
    MW.put_table(D, str(tmp_path / 'not there.npz'))         # a second job of the chain: nothing to do

    def build(T, wl, g, cap):
        np.array([1, 10], dtype=np.int64).tofile(g + '.meta')

    class Done:
        returncode = 0

    def run(cmd, **kw):
        name = os.path.basename(cmd[1])[:-3]
        asked.append(name)
        if name == 'marked_coarsen':
            np.savez(cmd[6], eta=0.01)
            np.savez(cmd[5] + '.table.npz', tab=np.zeros((2, 64)))
        elif name == 'marked_split':
            np.savez(cmd[5], tab=np.zeros((2, 64)))
        else:
            assert os.path.exists(kw['env']['WARM']) and os.path.exists(kw['env']['WARM_GRAPH'] + '.table.npz')
            asked[-1] += f" {len(np.load(cmd[2] + '.table.npz')['tab'])}"
            np.savez(cmd[3], eta=0.01, dual=0.01)
            kw['stdout'].write('eta = 0.01 (dual 0.01)\n')
        return Done()
    monkeypatch.setattr(ML.MG, 'window_bits', lambda s: None)
    monkeypatch.setattr(ML.MG, 'build', build)
    monkeypatch.setattr(ML.subprocess, 'run', run)
    for f in ('PRUNE', 'GPU_LOCK', 'ROWGEN'):
        monkeypatch.delenv(f, raising=False)
    monkeypatch.setenv('MERGE', '0.25')
    assert ML.main(D, 'all', f'{D}/g0.table.npz', 2) == 2
    assert asked == ['marked_lp 3', 'marked_coarsen', 'marked_split', 'marked_lp 2'], asked


def test_a_finished_run_can_go_on_growing(tmp_path, monkeypatch):
    """OUT/more: the end of the last table is set aside, nothing is lost; not if it has reached 0; a start without it changes nothing"""
    import marked_grow as MW
    d = tmp_path / 'u'
    d.mkdir()
    names = ['on.npz', 'point.npz', 'point0.npz', 'last0.npz', 'x.part.key', 'x.sub.phase2.npz']
    for f in names + ['g10.key', 'g10.last', 'p9.npz', 'log.txt']:
        (d / f).write_text(f)
    (d / 'last').write_text('10')
    (d / 'spent').write_text('19.3')
    np.savez(d / 'p10.npz', eta=1.0)
    np.savez(d / 'on.point.npz', eta=0.0)
    before = sorted(os.listdir(d))
    MW.reopen(str(d))
    assert sorted(os.listdir(d)) == before
    (d / 'more').write_text('')
    monkeypatch.setattr(MW, 'closed', lambda f: float(np.load(f)['eta']) == 0)
    MW.reopen(str(d))                                      # solved on, it is at 0
    assert sorted(os.listdir(d)) == sorted(before + ['more'])
    np.savez(d / 'on.point.npz', eta=0.5)
    MW.reopen(str(d))
    assert sorted(os.listdir(d)) == sorted(['g10.key', 'g10.last', 'p9.npz', 'p10.npz', 'log.txt', 'ended10'])
    assert sorted(os.listdir(d / 'ended10')) == sorted(names + ['on.point.npz', 'last', 'spent'])
    assert all((d / 'ended10' / f).read_text() == f for f in names)


@pytest.mark.parametrize('swap', [0.0, 0.15])
def test_room_for_a_split_at_the_limit(tmp_path, monkeypatch, swap):
    """at the limit of the rows merging at the usual price frees almost nothing: the loop ends there, or with SWAP asks for so much that the next split can add this share"""
    import marked_loop as ML
    D, rows, asked, grown = str(tmp_path / 'loop'), [1000], [], []
    os.makedirs(D)

    def build(T, wl, g, cap):
        np.array([1, rows[0]], dtype=np.int64).tofile(g + '.meta')

    class Done:
        returncode = 0

    def run(cmd, **kw):
        if cmd[1].endswith('marked_coarsen.py'):
            free = max(0.005, float(kw['env'].get('FREE', '0')))
            asked.append(free)
            rows[0] = int(rows[0] * (1 - free))
            np.array([1, rows[0]], dtype=np.int64).tofile(cmd[5] + '.meta')
            np.savez(cmd[6], eta=0.01, dual=0.01)
        elif cmd[1].endswith('marked_split.py'):
            grown.append(float(cmd[6]))
            rows[0] = int(rows[0] * (1 + grown[-1]))
            np.savez(cmd[5], tab=np.zeros((2, 64)))
        else:
            np.savez(cmd[3], eta=0.01, dual=0.01)
            kw['stdout'].write('eta = 0.01 (dual 0.01)\n')
        return Done()
    monkeypatch.setattr(ML.MG, 'window_bits', lambda s: None)
    monkeypatch.setattr(ML.MG, 'build', build)
    monkeypatch.setattr(ML.subprocess, 'run', run)
    for k in ('PRUNE', 'GPU_LOCK', 'MERGE_MOST'):
        monkeypatch.delenv(k, raising=False)
    monkeypatch.setenv('MAXROWS', '1010')
    monkeypatch.setenv('MERGE', '0.25')
    monkeypatch.setenv('GROW', '0.4')
    monkeypatch.setenv('SWAP', str(swap))
    table = str(tmp_path / 'table.npz')
    np.savez(table, tab=np.zeros((2, 64)))
    last = ML.main(D, 'all', table, 5)
    if not swap:
        assert last == 0 and not grown
        return
    assert last == 5 and len(grown) == 5 and min(grown) > swap - 0.01 and rows[0] <= 1010
    assert all(0.1 < f < 0.16 for f in asked)
