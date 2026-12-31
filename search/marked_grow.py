"""The growth loop of the marked programme on one large card, from a table and a solved point found on a small one (2026-12-28, ROADMAP P.6, unit 296).

  loop    search/marked_loop.py: solve, split the states where the multipliers ask for memory, lift, solve ... until the value is 0 or HOURS are used (with MERGE the rows never quite fill the card);
  last    the last table once more, for MAXIT_LAST iterations; ROWGEN=1: all solves on the nearly tight rows (search/marked_rowgen.py), and if the value is not 0 the last one looks for a point that
          satisfies every row at an eta OVER (4, 7, 12 % in turn) above it, which takes minutes instead of hours;
  finish  search/marked_unit.py: integers and the independent check, for the value 0 or, below BOUND, for the bound that it is.
Everything is kept when it is done and the solves have checkpoints: a job that is cut off goes on where it was.

usage: marked_grow.py OUT SEED.npz SECTOR.npy|all        env TABLE=file (round 1 is this table, grown elsewhere from the seed's, with the map in `old`), MAXROWS (at most what the card holds, unless ROWGEN=1; main memory needs about 40 bytes a row), HOURS (for the rounds, over all jobs of a chain), ROUNDS (200), GROW, MERGE, MAXIT, MAXIT_LAST=60000, BOUND, BLOCKS (marked_graph.prune: only these blocks, e.g. the calm part; ends after the rounds), and those of marked_loop.py, marked_unit.py
usage: marked_grow.py pack GRAPH POINT.npz SEED.npz        the table and the point of GRAPH (files of a loop: DIR/g7 DIR/p7.npz), small enough for a shared disk"""
import os
import re
import shutil
import sys
import time
import zlib

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402
import marked_loop as LOOP            # noqa: E402
import marked_unit as MU              # noqa: E402

F4 = ('h', 'phi', 'u', 'theta')


def pack(graph, point, seed):
    T, Z = np.load(graph + '.table.npz'), np.load(point)
    e, m = MG.multipliers(Z)
    np.savez_compressed(seed, **{'T_' + f: T[f] for f in T.files if f != 'old'}, **{'P_' + f: Z[f].astype(np.float32) if f in F4 else Z[f] for f in Z.files if f not in ('mu', 'mu_at', 'mu_val', 'key')},
                        e=e, m=m, n=int(np.fromfile(graph + '.meta', dtype=np.int64)[1]), crc=zlib.crc32(Z['key'].tobytes()))
    print(f'{seed}: {os.path.getsize(seed) / 1e6:.0f} MB, {len(e)} multipliers')


def unpack(out, seed, sector):
    """DIR/g0.*, DIR/p0.npz as search/marked_loop.py wants them"""
    g, S = f'{out}/g0', np.load(seed)
    if not os.path.exists(g + '.table.npz'):
        MG.save({f[2:]: S[f] for f in S.files if f.startswith('T_')}, g + '.table.npz')
    if not os.path.exists(g + '.built'):
        MG.build_pruned(dict(np.load(g + '.table.npz')), MG.window_bits(sector), g, int(os.environ.get('LOG2CAP', '28')))
        open(g + '.built', 'w').close()
    key = np.fromfile(g + '.key', dtype=np.uint64)
    assert zlib.crc32(key.tobytes()) == int(S['crc']) and int(np.fromfile(g + '.meta', dtype=np.int64)[1]) == int(S['n']), 'the graph is not that of the seed'
    np.savez(f'{out}/p0.tmp.npz', key=key, mu_at=S['e'], mu_val=S['m'], **{f[2:]: S[f].astype(np.float64) if f[2:] in F4 else S[f] for f in S.files if f.startswith('P_')})
    os.replace(f'{out}/p0.tmp.npz', f'{out}/p0.npz')


def newest(d):
    """the last round of the loop in the directory d that has its table and its point; None if there is none"""
    if not os.path.isdir(d):
        return None
    return max((int(m.group(1)) for x in os.listdir(d) if (m := re.fullmatch(r'p(\d+)\.npz', x)) and os.path.exists(f'{d}/g{m.group(1)}.table.npz')), default=None)


def adopt(out, d, sector):
    """AFTER=ID/JOB: begin with the newest round of another unit (it may be running and delete old points meanwhile: then once more) in place of the seed; its files are copied, never changed.
    False if that unit has solved no round yet"""
    g = f'{out}/g0'
    for _ in range(6):
        r = newest(d)
        if not r:                                            # no round, or only round 0, which is the seed's own
            return False
        try:
            shutil.copyfile(f'{d}/p{r}.npz', f'{out}/p0.adopted'), shutil.copyfile(f'{d}/g{r}.table.npz', f'{out}/g0.table.adopted')
            Z = np.load(f'{out}/p0.adopted')
            key = Z['key']
            break
        except (FileNotFoundError, OSError, ValueError, KeyError) as e:
            print(f'round {r} of {d}: {e}; once more', flush=True)
            time.sleep(60)
    else:
        return False
    for f in [x for x in os.listdir(out) if x.startswith('g0') and x != 'g0.table.adopted']:      # of a start that was cut off
        os.remove(f'{out}/{f}')
    os.replace(f'{out}/g0.table.adopted', g + '.table.npz')
    MG.build_pruned(dict(np.load(g + '.table.npz')), MG.window_bits(sector), g, int(os.environ.get('LOG2CAP', '28')))
    open(g + '.built', 'w').close()
    assert np.array_equal(np.fromfile(g + '.key', dtype=np.uint64), key), 'the graph is not that of the point'
    print(f'begins with round {r} of {d}: {int(np.fromfile(g + ".meta", dtype=np.int64)[1])} rows, eta {float(Z["eta"]):.7f} (dual {float(Z["dual"]):.7f})', flush=True)
    os.replace(f'{out}/p0.adopted', f'{out}/p0.npz')
    return True


def put_table(out, table):
    """a table grown elsewhere (its `old` = the states of the seed's table, search/marked_represent.py) as round 1 of search/marked_loop.py: solved from the seed's point as it is, without the merge
    that a round begins with; later rounds go on as always"""
    if os.path.exists(f'{out}/g1.table.npz'):
        return
    for f in [f'g0.{e}' for e in ('blk', 'c', 'deg', 'dst', 'key', 'last', 'meta', 'tab', 'wl', 'table.npz')] + ['p0.npz']:
        to = f'{out}/' + f.replace('0', '0m', 1)             # what the merge would have left
        if not os.path.exists(to):
            os.symlink(os.path.abspath(f'{out}/{f}'), to)
    shutil.copy(table, f'{out}/g1.table.tmp')
    os.replace(f'{out}/g1.table.tmp', f'{out}/g1.table.npz')


def room():
    """rows that the card holds: 14 bytes each, 64 a vertex (0.047 a row), 26 for every state and letter, and what the blocks need"""
    import torch
    free = 0.93 * torch.cuda.get_device_properties(0).total_memory
    return int((free - 6e9) / 17.8)


def grow(out, sector):
    """round after round, until the loop ends by itself or HOURS are used (over all the jobs of a chain: OUT/spent, what a cut-off round took is not counted); the last round"""
    most, clock, f = float(os.environ.get('HOURS', 'inf')), time.time(), f'{out}/spent'
    before = float(open(f).read()) if os.path.exists(f) else 0.0
    last = lambda: max(int(m.group(1)) for x in os.listdir(out) if (m := re.fullmatch(r'p(\d+)\.npz', x)))      # noqa: E731
    r = last()
    if (r or os.environ.get('AFTER')) and closed(f'{out}/p{r}.npz'):       # cut off after the last round, or the other unit had reached 0
        return r
    while r < int(os.environ.get('ROUNDS', '200')):
        hours = before + (time.time() - clock) / 3600
        with open(f + '.tmp', 'w') as o:
            o.write(repr(hours))
        os.replace(f + '.tmp', f)
        if hours > most:
            print(f'{hours:.1f} hours of rounds, the end', flush=True)
            break
        if LOOP.main(out, sector, f'{out}/g0.table.npz', r + 1) <= r or closed(f'{out}/p{r + 1}.npz'):
            return last()
        r += 1
    return r


def closed(point):
    return LOOP.closed(np.load(point))


def last_solves(point):
    """what search/marked_rowgen.py is asked at the end, one attempt after the other until every row holds: the value 0 to a smaller tolerance, or every row at an eta a little above the
    value.  Too little room and it does not converge (rounds 22, 24: 2 % over the value the rows stayed violated by 1e-3 after 11 000 iterations, at 7 and 9 % they held to 1e-8 after 2 000).
    OMEGA_MIN_FIX: a floor for the weight between primal and dual steps; without one it fell to 5e-6 at round 30, the primal steps grew and the violation rose from 5e-4 to 5e-3 (2026-12-29)"""
    Z, E = np.load(point), os.environ
    v, steps = max(float(Z['eta']), float(Z['dual'])), E.get('STEPS_LAST', '4000 4000 4000')
    if v <= float(E.get('ETA_STOP', '2e-6')):
        return [dict(TOL=E.get('TOL_LAST', '3e-6'), STEPS=steps)]
    room = float(E.get('ROOM', '1e-4'))                      # and at least that much, twice, three times: near 0 a share of the value is no room at all
    return [dict(TOL='1e-9', STEPS=steps, FIX_ETA=repr(v + max(v * float(x), room * (k + 1))), OMEGA_MIN=E.get('OMEGA_MIN_FIX', '2e-4')) for k, x in enumerate(E.get('OVER', '0.04 0.07 0.12').split())]


def solve_on(g, start, out):
    """a value below NEAR0 at the end of the loop may be 0: solve on, longer and to a smaller tolerance, before anything else (unit 302, 2026-12-30: -0.0001, then 0.0001 after 12 000 iterations more)"""
    Z, E, f = np.load(start), os.environ, f'{out}/on.point.npz'
    if LOOP.closed(Z) or max(float(Z['eta']), float(Z['dual'])) > float(E.get('NEAR0', '3e-4')):
        return start
    if not os.path.exists(f):
        MU.run('marked_rowgen.py', g, f, STATE=f'{out}/on.npz', WARM=start, WARM_GRAPH=g, TOL=E.get('TOL_LAST', '3e-6'), STEPS=E.get('STEPS_ON', '4000 5000 5000 5000 5000 5000'), LOOKS='0')
    Z = np.load(f)
    print(f'solved on: eta {float(Z["eta"]):.7f} (dual {float(Z["dual"]):.7f}, kkt {float(Z["kkt"]):.1e}), largest violation {float(Z["worst"]):.1e} on all rows', flush=True)
    return f


def last_point(g, start, out, point):
    """the attempts; a job that is cut off goes on with the one it was at"""
    start = solve_on(g, start, out)
    if LOOP.closed(np.load(start)) and os.path.exists(f'{out}/on.npz'):
        shutil.copy(start, point + '.tmp')
        return os.replace(point + '.tmp', point)
    for k, q in enumerate(last_solves(start)):
        f = f'{out}/point{k}.npz'
        if not os.path.exists(f):
            MU.run('marked_rowgen.py', g, f, STATE=f'{out}/last{k}.npz', WARM=start, WARM_GRAPH=g, **q)
        worst = float(np.load(f)['worst'])
        print(f'attempt {k}: {q}: largest violation {worst:.1e} on all rows', flush=True)
        if 'FIX_ETA' not in q or worst <= 1e-6:
            break
    os.replace(f, point)


def reopen(out):
    """OUT/more, a file made by hand: a run that had ended goes on growing (its limits were raised).  What belongs to the end of the last table is set aside in OUT/ended<r>, nothing is
    deleted, and the hours count anew.  Without it a larger MAXROWS does nothing, since OUT/last says that the growth is over (unit 302, 2026-12-31).  Not if the last table has reached 0"""
    if not os.path.exists(f'{out}/more'):
        return
    done = f'{out}/last'
    if os.path.exists(done):
        r = int(open(done).read())
        if any(os.path.exists(f) and closed(f) for f in (f'{out}/p{r}.npz', f'{out}/on.point.npz')):
            return print(f'round {r} has reached 0: OUT/more is left alone', flush=True)
        aside, n = f'{out}/ended{r}', 0
        os.makedirs(aside, exist_ok=True)
        for f in sorted(os.listdir(out)):                    # `last` goes at the very end: a start that is cut off here does the rest next time
            if re.fullmatch(r'on\.npz|on\.point\.npz|point\d*\.npz|last\d+\.npz|ckpt_last\.npz|x\..*|x', f):
                os.replace(f'{out}/{f}', f'{aside}/{f}')
                n += 1
        if os.path.exists(f'{out}/spent'):
            os.replace(f'{out}/spent', f'{aside}/spent')
        os.replace(done, f'{aside}/last')
        print(f'goes on growing after round {r}; {n} files of its end are in {aside}', flush=True)
    os.remove(f'{out}/more')


def main(out, seed, sector):
    os.makedirs(out, exist_ok=True)
    reopen(out)
    if not os.path.exists(f'{out}/p0.npz'):
        other = os.environ.get('AFTER')                      # beside the directory of this unit: RUNS/ID/JOB
        if not other or not adopt(out, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(out))), other), sector):
            unpack(out, seed, sector)
    if os.environ.get('TABLE'):
        put_table(out, os.environ['TABLE'])
    os.environ['PRUNE'] = '1'
    rowgen = os.environ.get('ROWGEN', '0') == '1'
    os.environ['MAXROWS'] = str(min(float('inf') if rowgen else room(), float(os.environ.get('MAXROWS', 'inf'))))
    print(f'at most {float(os.environ["MAXROWS"]):.3g} rows', flush=True)
    done = f'{out}/last'
    if not os.path.exists(done):
        r = grow(out, sector)
        with open(done + '.tmp', 'w') as f:
            f.write(str(r))
        os.replace(done + '.tmp', done)
    r = int(open(done).read())
    if os.environ.get('BLOCKS'):                             # only the rows of some blocks (the calm part, unit 300): a floor, no certificate
        Z = np.load(f'{out}/p{r}.npz')
        return print(f'round {r}: {int(np.fromfile(f"{out}/g{r}.meta", dtype=np.int64)[1])} rows, eta {float(Z["eta"]):.7f} (dual {float(Z["dual"]):.7f}); only the rows of the blocks in BLOCKS, so no certificate', flush=True)
    g, p = f'{out}/g{r}', f'{out}/point.npz'
    if rowgen and not os.path.exists(p):
        last_point(g, f'{out}/p{r}.npz', out, p)
    if not os.path.exists(p):
        MU.run('marked_lp.py', g, p, CKPT=f'{out}/ckpt_last.npz', WARM=f'{out}/p{r}.npz', WARM_GRAPH=g, MAXIT=os.environ.get('MAXIT_LAST', '60000'), TOL=os.environ.get('TOL_LAST', '3e-6'))
    MU.finish(sector, g, p, f'{out}/x')


if __name__ == '__main__':
    pack(*sys.argv[2:5]) if sys.argv[1] == 'pack' else main(*sys.argv[1:4])
