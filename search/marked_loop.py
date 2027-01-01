"""The split loop on marked tables (2026-12-27, ROADMAP P.2): solve, split where the dual breaks the flip (marked_split.py), lift, solve, ...

usage: marked_loop.py DIR SECTOR.npy|all TABLE.npz ROUNDS      env GROW (0.5), PRUNE=1, MERGE (price, e.g. 0.25: before every split merge states that do not pay; needs PRUNE=1), MERGE_MOST (then the price follows the rate at which the value falls, up to this), MOST, MAXROWS (4e7), ETA_STOP (2e-6; the end only if KKT_STOP (5e-5) and WORST_STOP (1e-3, violation on all rows) hold too, else it solves on, AGAIN (4) times), GPU_LOCK, and those of marked_lp.py
To go on from a solved point: DIR/g0.*, g0.table.npz and p0.npz.  TABLE.npz: from marked_sea.py (GRAPH.table.npz).  DIR/g{r}.* the graphs (the last two are kept), g{r}.table.npz the tables, p{r}.npz the points, log.txt.  DIR/stop ends it.
CKPT_EVERY=seconds: checkpoints of the solves.  ROWGEN=1: solves on the nearly tight rows (search/marked_rowgen.py; its THETA, STEPS, CARD), for tables of which not all rows fit on the card.  main returns the last round that was solved."""
import fcntl
import glob
import math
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



def price(D, r):
    """what merging may cost before round r, in shares of the value for a share of the rows.  With value ~ rows^-x a merge pays up to the price x (53 660 windows, x about 6: 0 at 20.7e6 rows with 0.25, 17.1e6
    with 1.2; 2026-12-31).  x (DIR/values) from the last round and the latest one before it with at least 15 % fewer rows; at least MERGE and at most MERGE_MOST; without MERGE_MOST it is MERGE.  Only from
    x = 1.5 on, near the end: with a smaller one merging takes what the split adds and the table stands still (unit 296: 22.99, 24.66, 23.80e9 rows with prices of 0.6 and 1.08, where 0.25 had added 27 % a round)"""
    least, most = float(os.environ.get('MERGE', '0')), float(os.environ.get('MERGE_MOST', '0'))
    f = f'{D}/values'
    if most <= least or not os.path.exists(f):
        return least
    was = {int(a): (float(b), float(c)) for a, b, c in (ln.split() for ln in open(f) if ln.count(' ') == 2)}
    if r - 1 not in was:
        return least
    n1, v1 = was[r - 1]
    small = [q for q in was if q < r - 1 and 1.15 * was[q][0] <= n1]
    if not small or was[max(small)][1] <= 0:                 # no growth to judge by
        return least
    n0, v0 = was[max(small)]
    x = math.log(v0 / max(v1, 1e-3 * v0)) / math.log(n1 / n0)
    return min(most, x) if x >= max(1.5, least) else least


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
                free, swap = {}, float(E.get('SWAP', '0'))   # at the limit: so many rows go that a split can add this share again (without it the loop ends there)
                if swap > 0:
                    n = int(np.fromfile(g0 + '.meta', dtype=np.int64)[1])
                    free = dict(FREE=repr(round(max(0.0, 1 - 0.98 * most / (n * (1 + swap))), 4)))
                run([f'{HERE}/marked_coarsen.py', g0, p0, sector, g0 + 'm', f'{D}/p{r - 1}m.npz'], dict(PRICE=repr(price(D, r)), MOST=E.get('MOST', '0.1'), LOG2CAP=str(cap), **free), 'pass|->|must go')
            g0, p0 = g0 + 'm', f'{D}/p{r - 1}m.npz'
        if not os.path.exists(g + '.table.npz'):
            if r:
                n0 = next((int(np.fromfile(g0 + e, dtype=np.int64)[-1]) for e in ('.rows', '.meta') if os.path.exists(g0 + e)), 0)      # .rows: of a merged graph that was not built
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
                MG.build_pruned(T, wl, g, cap)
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
        with open(f'{D}/values', 'a') as f:                  # for price()
            z = np.load(p)
            f.write(f'{r} {ne} {(float(z["eta"]) + float(z["dual"])) / 2!r}\n')
        for f in glob.glob(f'{D}/g{r - 2}.*') + glob.glob(f'{D}/g{r - 2}m*') + [f'{D}/p{r - 2}.npz', f'{D}/p{r - 2}m.npz']:
            if r > 2 and not f.endswith('.table.npz') and os.path.exists(f):
                os.remove(f)
        if closed(np.load(p)):
            say('closed')
            return r
    return rounds


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]))
