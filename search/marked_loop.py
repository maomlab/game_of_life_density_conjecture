"""The split loop on marked tables (2026-12-27, ROADMAP P.2): solve, split where the dual breaks the flip (marked_split.py), lift, solve, ...

usage: marked_loop.py DIR SECTOR.npy|all TABLE.npz ROUNDS      env GROW (0.5), PRUNE=1, MAXROWS (4e7), ETA_STOP (2e-6), GPU_LOCK, and those of marked_lp.py
To go on from a solved point: DIR/g0.*, g0.table.npz and p0.npz.  TABLE.npz: from marked_sea.py (GRAPH.table.npz).  DIR/g{r}.* the graphs (the last two are kept), g{r}.table.npz the tables, p{r}.npz the points, log.txt.  DIR/stop ends it."""
import fcntl
import glob
import os
import re
import shutil
import subprocess
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def main(D, sector, table, rounds):
    E = os.environ
    os.makedirs(D, exist_ok=True)
    log = open(f'{D}/log.txt', 'a')

    def say(m):
        print(f'{time.strftime("%H:%M:%S")} {m}', file=log, flush=True)

    def run(cmd, env, keep):
        p = subprocess.run([sys.executable, *cmd], env={**E, **env}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for ln in p.stdout.splitlines():
            if p.returncode or re.search(keep, ln):
                say('  ' + ln[:300])
        if p.returncode:
            sys.exit(f'{cmd[0]} failed')
        return p.stdout
    wl, cap = MG.window_bits(sector), int(E.get('LOG2CAP', '27'))
    for r in range(rounds + 1):
        g, p = f'{D}/g{r}', f'{D}/p{r}.npz'
        if os.path.exists(p):
            continue
        if os.path.exists(f'{D}/stop'):
            say('stopped by file')
            return
        if not os.path.exists(g + '.table.npz'):
            if r:
                run([f'{HERE}/marked_split.py', f'{D}/g{r - 1}', f'{D}/g{r - 1}.table.npz', f'{D}/p{r - 1}.npz', g + '.table.npz', E.get('GROW', '0.5')], {}, 'defect|separable|splitting|states|->')
            else:
                shutil.copy(table, g + '.table.npz')
        T = dict(np.load(g + '.table.npz'))
        if E.get('PRUNE', '0') == '1':                       # without the rows that no oscillator reads (csrc/marked_prune.c)
            if not os.path.exists(g + '.built'):
                MG.build(T, wl, g + 'u', cap)
                MG.prune(g + 'u', g)
                for e in ('c', 'dst', 'key', 'deg', 'blk'):
                    os.remove(f'{g}u.{e}')
                open(g + '.built', 'w').close()
        else:
            MG.build(T, wl, g, cap)
        ne = int(np.fromfile(g + '.meta', dtype=np.int64)[1])
        if ne > float(E.get('MAXROWS', '4e7')):
            say(f'round {r}: {ne} rows, the end')
            return
        with open(E.get('GPU_LOCK', f'{D}/lock'), 'a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            o = run([f'{HERE}/marked_lp.py', g, p], dict(WARM=f'{D}/p{r - 1}.npz', WARM_GRAPH=f'{D}/g{r - 1}') if r else {}, 'start')
        ln = [x for x in o.splitlines() if x.startswith('eta =')][-1]
        say(f'round {r}: {len(T["tab"])} states, {ne} rows, {ln}')
        for f in glob.glob(f'{D}/g{r - 2}.*') + [f'{D}/p{r - 2}.npz']:
            if r > 2 and not f.endswith('.table.npz') and os.path.exists(f):
                os.remove(f)
        z = np.load(p)
        if max(float(z['eta']), float(z['dual'])) <= float(E.get('ETA_STOP', '2e-6')):
            say('closed')
            return


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]))
