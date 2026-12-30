"""How small can a table of value 0 be?  From a closed table (search/marked_loop.py): merge the states whose potentials differ least for the rows they free (marked_coarsen.py, SHARE), solve again, keep the smaller table if
its value is still 0, else try half the share from the last closed one (2026-12-29, ROADMAP G.11).

usage: marked_shrink.py GRAPH POINT.npz SECTOR.npy|all DIR      env SHARE (0.2), LEAST (0.02: the end when a smaller share than this is needed), ETA_STOP (5e-6), KKT_STOP (5e-5), GPU_LOCK, LOG2CAP, and those of marked_lp.py
DIR/log.txt; DIR/s{n}.* the closed tables, DIR/s{n}.npz their points (the last one is kept, with every table)."""
import fcntl
import glob
import os
import subprocess
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_loop as LOOP            # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def rows(g):
    return int(np.fromfile(g + '.meta', dtype=np.int64)[1])


def main(g, p, sector, D):
    E = os.environ
    os.makedirs(D, exist_ok=True)
    log = open(f'{D}/log.txt', 'a')

    def say(m):
        print(f'{time.strftime("%H:%M:%S")} {m}', file=log, flush=True)

    def run(name, args, env):
        o = subprocess.run([sys.executable, f'{HERE}/{name}', *args], env={**E, **env, 'PYTHONUNBUFFERED': '1'}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if o.returncode:
            say(o.stdout[-1500:])
            sys.exit(f'{name} failed')
        return o.stdout
    share, n = float(E.get('SHARE', '0.2')), 0
    say(f'from {rows(g)} rows')
    while share >= float(E.get('LEAST', '0.02')):
        t, q = f'{D}/t', f'{D}/t.npz'
        for f in glob.glob(t + '.*') + glob.glob(t + 'u.*') + glob.glob(t + '0.npz'):
            os.remove(f)
        o = run('marked_coarsen.py', [g, p, sector, t, f'{D}/t0.npz'], dict(SHARE=str(share)))
        with open(E.get('GPU_LOCK', f'{D}/lock'), 'a') as lk:
            fcntl.flock(lk, fcntl.LOCK_EX)
            ln = [x for x in run('marked_lp.py', [t, q], dict(WARM=f'{D}/t0.npz', WARM_GRAPH=t)).splitlines() if x.startswith('eta =')][-1]
        good, n0 = LOOP.closed(np.load(q)), rows(t)
        say(f'share {share:.3f}: {rows(g)} -> {n0} rows, {len(np.load(t + ".table.npz")["tab"])} states: {"CLOSED" if good else "not closed"}; {ln[:150]}')
        if good and n0 < 0.995 * rows(g):
            n += 1
            new = f'{D}/s{n}'
            for f in glob.glob(t + '.*') + glob.glob(t + 'u.*'):          # links of a graph name the files: made anew
                b = new + f[len(t):]
                if os.path.islink(f):
                    a = os.readlink(f)
                    os.symlink(new + a[len(t):] if a.startswith(t) else a, b)
                    os.remove(f)
                else:
                    os.replace(f, b)
            for f in [f'{D}/s{n - 1}.npz'] + [x for x in glob.glob(f'{D}/s{n - 1}.*') + glob.glob(f'{D}/s{n - 1}u.*') if not x.endswith('.table.npz')]:
                if n > 1 and os.path.lexists(f):
                    os.remove(f)
            g, p = new, new + '.npz'
        else:
            share /= 2
    say(f'the end: {rows(g)} rows')


if __name__ == '__main__':
    main(*sys.argv[1:5])
