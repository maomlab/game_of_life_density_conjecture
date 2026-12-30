"""The split loop on marked tables (2026-12-27, ROADMAP P.2): solve, split where the dual breaks the flip (marked_split.py), lift, solve, ...

usage: marked_loop.py DIR SECTOR.npy|all TABLE.npz ROUNDS      env GROW (0.5), PRUNE=1, MERGE (price, e.g. 0.25: before every split merge states that do not pay; needs PRUNE=1), MOST, MAXROWS (4e7), ETA_STOP (2e-6; the end only if KKT_STOP (5e-5) and WORST_STOP (1e-3, violation on all rows) hold too, else it solves on, AGAIN (4) times), GPU_LOCK, and those of marked_lp.py
To go on from a solved point: DIR/g0.*, g0.table.npz and p0.npz.  TABLE.npz: from marked_sea.py (GRAPH.table.npz).  DIR/g{r}.* the graphs (the last two are kept), g{r}.table.npz the tables, p{r}.npz the points, log.txt.  DIR/stop ends it.
CKPT_EVERY=seconds: checkpoints of the solves.  ROWGEN=1: solves on the nearly tight rows (search/marked_rowgen.py; its THETA, STEPS, CARD), for tables of which not all rows fit on the card.  main returns the last round that was solved."""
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


def low(z):
    return max(float(z['eta']), float(z['dual'])) <= float(os.environ.get('ETA_STOP', '2e-6'))


def closed(z):
    """the value is 0: small, and the solve has settled on ALL rows.  A solve on the nearly tight rows that has not settled lies below the value: 70 074 windows gave -0.0003 / -0.0001 (KKT 2e-4, rows outside
    violated by 0.16) and 0.0009 after 16 000 more iterations (2026-12-29)"""
    E, f = os.environ, getattr(z, 'files', z)
    worst = float(z['worst']) if 'worst' in f else 0.0
    return low(z) and ('kkt' not in f or float(z['kkt']) <= float(E.get('KKT_STOP', '5e-5'))) and worst <= float(E.get('WORST_STOP', '1e-3'))     # nan: not looked at



def main(D, sector, table, rounds):
    E = os.environ
    os.makedirs(D, exist_ok=True)
    log = open(f'{D}/log.txt', 'a')

    def say(m):
        print(f'{time.strftime("%H:%M:%S")} {m}', file=log, flush=True)

    def run(cmd, env, keep):
        with open(f'{D}/now.log', 'w') as f:                 # what the running step prints, to be read while it runs
            p = subprocess.run([sys.executable, *cmd], env={**E, **env, 'PYTHONUNBUFFERED': '1'}, stdout=f, stderr=subprocess.STDOUT)
        with open(f'{D}/now.log') as f:
            said = f.read()
        for ln in said.splitlines():
            if p.returncode or re.search(keep, ln):
                say('  ' + ln[:300])
        if p.returncode:
            sys.exit(f'{cmd[0]} failed')
        return said
    wl, cap, most = MG.window_bits(sector), int(E.get('LOG2CAP', '27')), float(E.get('MAXROWS', '4e7'))
    done = [int(m.group(1)) for f in os.listdir(D) if (m := re.fullmatch(r'p(\d+)\.npz', f))]
    for r in range(max(done, default=-1) + 1, rounds + 1):   # after the last solved round: the points before the last two are gone
        g, p = f'{D}/g{r}', f'{D}/p{r}.npz'
        if os.path.exists(f'{D}/stop'):
            say('stopped by file')
            return r - 1
        g0, p0 = f'{D}/g{r - 1}', f'{D}/p{r - 1}.npz'         # what this round starts from
        if r and float(E.get('MERGE', '0')) > 0:             # first forget what does not pay (search/marked_coarsen.py)
            if not os.path.exists(f'{D}/p{r - 1}m.npz'):
                for f in glob.glob(f'{g0}m*'):
                    os.remove(f)
                run([f'{HERE}/marked_coarsen.py', g0, p0, sector, g0 + 'm', f'{D}/p{r - 1}m.npz'], dict(PRICE=E['MERGE'], MOST=E.get('MOST', '0.1'), LOG2CAP=str(cap)), 'pass|->')
            g0, p0 = g0 + 'm', f'{D}/p{r - 1}m.npz'
        if not os.path.exists(g + '.table.npz'):
            if r:
                n0 = int(np.fromfile(g0 + '.meta', dtype=np.int64)[1]) if os.path.exists(g0 + '.meta') else 0
                grow = min(float(E.get('GROW', '0.5')), 0.98 * most / max(n0, 1) - 1)      # no more than what fits
                if grow < 0.02:
                    say(f'round {r}: {n0} rows leave no room, the end')
                    return r - 1
                run([f'{HERE}/marked_split.py', g0, g0 + '.table.npz', p0, g + '.table.npz', str(grow)], {}, 'defect|separable|splitting|states|->')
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
        if ne > most:
            say(f'round {r}: {ne} rows, the end')
            return r - 1
        with open(E.get('GPU_LOCK', f'{D}/lock'), 'a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            env = dict(WARM=p0, WARM_GRAPH=g0) if r else {}
            rowgen = r > 0 and E.get('ROWGEN', '0') == '1'
            if rowgen:                                       # the point after every stretch: a solve that is cut off goes on from there
                env['STATE'] = f'{D}/state{r}.npz'
            elif 'CKPT_EVERY' in E:                          # a solve that is cut off goes on where it was
                env['CKPT'] = f'{D}/ckpt{r}.npz'
                if os.path.exists(env['CKPT']):
                    env = dict(CKPT=env['CKPT'])
            o = run([f'{HERE}/marked_rowgen.py' if rowgen else f'{HERE}/marked_lp.py', g, p], env, 'start|going on|card|LOOK|all rows|slack <')
            for f in (f'{D}/ckpt{r}.npz', f'{D}/state{r}.npz'):
                if os.path.exists(f):
                    os.remove(f)
            for again in range(int(E.get('AGAIN', '4')) if rowgen else 0):       # it looks like 0 but has not settled: solve on
                if not low(z := np.load(p)) or closed(z):
                    break
                say(f'  looks like 0 but has not settled (KKT {float(z["kkt"]):.1e}, worst violation {float(z["worst"]):.1e}): solving on')
                o = run([f'{HERE}/marked_rowgen.py', g, p], dict(WARM=p, WARM_GRAPH=g), 'start|card|LOOK|all rows|slack <')
        ln = [x for x in o.splitlines() if x.startswith('eta =')][-1]
        say(f'round {r}: {len(T["tab"])} states, {ne} rows, {ln}')
        for f in glob.glob(f'{D}/g{r - 2}.*') + glob.glob(f'{D}/g{r - 2}m*') + [f'{D}/p{r - 2}.npz', f'{D}/p{r - 2}m.npz']:
            if r > 2 and not f.endswith('.table.npz') and os.path.exists(f):
                os.remove(f)
        if closed(np.load(p)):
            say('closed')
            return r
    return rounds


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]))
