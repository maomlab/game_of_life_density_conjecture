"""Every period, one LP, from the windows to a checked certificate (2026-12-27, ROADMAP P.2, P.5): the closed period-2 table as the sea, left two letters before a defect, three letters at defects.

  graph   csrc/marked_orbits.c (4.57e9 rows and 211 M vertices on all windows; about 45 GB of memory, 25 GB of files), then without the rows that no oscillator reads (csrc/marked_prune.c);
  solve   search/marked_lp.py on one card (14 bytes a row, 80 a column, 26 for every state and letter), starting the sea from the period-2 certificate, with checkpoints;
  exact   only if the value is at most ETA_STOP: search/marked_exact.py;
  check   search/marked_check.py, on a graph of its own; the potentials found are only its starting point.
Every step is kept when it is done, a job that is cut off goes on where it was.

usage: marked_unit.py OUT SEA_TABLE.npz SEA_CERT.npz|- SECTOR.npy|all        env LOG2CAP=29, ETA_STOP=5e-5, BOUND=v (a value above ETA_STOP but below v is made exact too), CHECK_LOG2CAP=30, and those of marked_lp.py and marked_exact.py"""
import os
import subprocess
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402
import marked_sea as MS               # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def run(script, *args, **env):
    if subprocess.run([sys.executable, f'{HERE}/{script}', *args], env={**os.environ, **env}).returncode:
        sys.exit(f'{script} failed')


def graph(out, table, sector):
    g = f'{out}/g'
    if not os.path.exists(g + '.built'):
        if not os.path.exists(g + '0.built'):
            T = MS.drop_table(np.load(table)['tab'], log=lambda m: print(m, flush=True))
            MG.save(T, g + '0.table.npz')
            MG.build(T, MG.window_bits(sector), g + '0', int(os.environ.get('LOG2CAP', '29')))
            open(g + '0.built', 'w').close()
        MG.prune(g + '0', g)                                # without the rows that no oscillator reads
        open(g + '.built', 'w').close()
        for e in ('c', 'dst', 'key', 'deg', 'blk'):         # 26 GB that nothing reads any more
            os.remove(f'{g}0.{e}')
    nv, ne = np.fromfile(g + '.meta', dtype=np.int64)
    print(f'graph: {nv} vertices, {ne} rows', flush=True)
    return g


def hint(g, x, out):
    """the potentials of the exact stage for search/marked_check.py: by pairs of states, in its units, for every vertex and the same strip upside down, whose states change places.  Until 2027-01-01 the second
    half had the flips of the two states (m[q], m[k]): mostly no vertices, and a wrong value at the others, half of them too high, which lifts everything behind them (61 871 windows: 52 sweeps, now 1)"""
    key, h = np.fromfile(g + '.key', dtype=np.uint64).astype(np.int64), np.fromfile(x + '.h', dtype=np.int64) * 840
    k, q = (key >> 25) & 0x1FFFFFF, key & 0x1FFFFFF
    np.stack([np.concatenate([key & 0x3FFFFFFFFFFFF, q << 25 | k]), np.concatenate([h, h])], axis=1).tofile(out)


def allowed(nv):
    """vertices that a check visits, against those of the pruned graph, on all windows.  Counted: 1.33 at 9.3e6, 1.17 at 2.4e7, 1.11 at 5.2e7, 1.083 at 1.03e8, 1.073 at 1.47e8, 1.068 at 1.91e8, 1.052 at 7.8e8
    (2026-12-31); the steps are 1.175 to 1.18 times the rows at every size"""
    return (1.05 + 4e6 / nv) * nv


def check_needs(nv, ne, fold=False):
    """for all windows, from the vertices and rows of the graph: the size of the hash table that search/marked_check.py needs (bits) and the main memory with its steps kept (GB).  It does not fold by the flip:
    twice the vertices and the steps, and its hash table may be filled to 0.7.  With FOLD=1 it does"""
    cap, f = 20, 1 if fold else 2
    while f * allowed(nv) > 0.66 * 2 ** cap:
        cap += 1
    return cap, (12.0 * 2 ** cap + 26.0 * f * allowed(nv) + 4.13 * f * 1.18 * ne) / 1e9


def closed_needs(nv):
    """the same for the check that keeps no step (CLOSED=1, folded by the flip): every step that is allowed, also from vertices that the pruning took out"""
    cap, n = 20, 1.1 * allowed(nv)
    while n > 0.66 * 2 ** cap:
        cap += 1
    return cap, (max(8.0 * 2 ** cap + 8 * n, 17 * n) + 3e9) / 1e9


def checked(sector, g, x):
    """the independent check.  With STORE_GB, on all windows: not begun if its steps do not fit into that much memory, since without them it takes days (2026-12-31), and a card would wait for it; then it is a job
    of its own.  First as it always was, on the whole graph.  Where that does not fit: without steps, if the pruning wrote down which blocks went (g.gone; every allowed step then has its inequality, CLOSED=1);
    then on the graph folded by the flip with its steps (FOLD=1)"""
    if os.path.exists(x + '.checked'):
        return True
    cap, fold = os.environ.get('CHECK_LOG2CAP', '30'), os.environ.get('FOLD', '0')
    if sector == 'all' and 'STORE_GB' in os.environ:
        size = [int(a) for a in np.fromfile(g + '.meta', dtype=np.int64)]
        bits, gb = check_needs(*size, fold == '1')
        if gb > float(os.environ['STORE_GB']) and os.path.exists(g + '.gone') and closed_needs(size[0])[1] <= float(os.environ['STORE_GB']):
            run('marked_lean_close.py', x + '.exact.npz', g + '.gone', x + '.closed.npz')
            hint(g, x, x + '.hint')
            try:
                run('marked_check.py', x + '.closed.npz', g + '.table.npz', sector, x + '.w', H0=x + '.hint', H0DIV='840', LOG2CAP=str(closed_needs(size[0])[0]), MAXSW='1000', FOLD='1', CLOSED='1', STORE='0')
                open(x + '.checked', 'w').close()
                return True
            except SystemExit:                               # no potentials with these weights of the lost blocks (M), which says nothing about the certificate
                print('the check without steps found no potentials; with steps, if they fit', flush=True)
        if gb > float(os.environ['STORE_GB']) and fold != '1':
            fold, (bits, gb) = '1', check_needs(*size, True)
        cap = str(bits)
        if gb > float(os.environ['STORE_GB']):
            print(f'the exact certificate {x}.exact.npz is not checked independently here: that takes {gb:.0f} GB of main memory (LOG2CAP={cap}, STORE=1, FOLD=1), more than STORE_GB={os.environ["STORE_GB"]}', flush=True)
            return False
    hint(g, x, x + '.hint')
    run('marked_check.py', x + '.exact.npz', g + '.table.npz', sector, x + '.w', H0=x + '.hint', LOG2CAP=cap, MAXSW='20000', FOLD=fold)
    open(x + '.checked', 'w').close()
    return True


def bound(sector, g, p, x):
    """the value is not 0: its size on all rows, rounded to integers with a little to spare, and checked: density <= 1/2 + eta / 2 on these windows (2026-12-28)"""
    if float(os.environ.get('BOUND', '0')) <= 0:
        return print('no exact stage: the value is not near 0 (BOUND=v: go on if it is below v)', flush=True)
    if not os.path.exists(x + '.state.npz'):
        run('marked_work_exact.py', 'value', g, p, x + '.state.npz')
    value = float(np.load(x + '.state.npz')['eta'])
    if value > float(os.environ['BOUND']):
        return print(f'no exact stage: the value on all rows, {value:.6f}, is no better than what is known', flush=True)
    if not os.path.exists(x + '.exact.npz'):
        run('marked_work_exact.py', 'positive', g, x + '.state.npz', x, MAXSW='20000')
    if not checked(sector, g, x):
        return
    Z = np.load(x + '.exact.npz')
    print(f'exact and checked: density <= {MG.bound(int(Z["eta_num"]), int(Z["D"]))} on {sector}', flush=True)


def main():
    out, table, cert, sector = sys.argv[1:5]
    os.makedirs(out, exist_ok=True)
    g, p, x = graph(out, table, sector), f'{out}/point.npz', f'{out}/x'
    if not os.path.exists(p):
        run('marked_lp.py', g, p, CKPT=f'{out}/ckpt.npz', **(dict(SEA_CERT=cert, SEA_TABLE=table) if cert != '-' else {}))
    finish(sector, g, p, x)


def made_from(state):
    """what a part was made from.  Not by its whole path: the same file has another one outside the container (2026-12-31: a marker with that path was not recognised, and three hours of phase 2 nearly went)"""
    st = os.stat(state)
    return f'{os.path.basename(state)} {st.st_size} {int(st.st_mtime)} {os.environ.get("THETA_PART")} {os.environ.get("MAXROWS_PART")}'


def finish(sector, g, p, x):
    """from a solved point to a checked certificate, whether its value is 0 or not"""
    Z = np.load(p)
    eta, dual = float(Z['eta']), float(Z['dual'])
    print(f'eta = {eta!r} (dual {dual!r}, kkt {float(Z["kkt"]):.1e})', flush=True)
    if os.environ.get('BLOCKS'):
        return print('only the rows of the blocks in BLOCKS were solved: a floor for the whole programme, not a certificate for a set of windows', flush=True)
    if max(eta, dual) > float(os.environ.get('ETA_STOP', '5e-5')):
        return bound(sector, g, p, x)
    state = [f for f in (f'{os.path.dirname(x)}/{n}.npz' for n in ('on', 'last0', 'last')) if os.path.exists(f)]     # of search/marked_grow.py: last_point; the newest
    if not os.path.exists(x + '.exact.npz') and os.environ.get('ROWGEN', '0') == '1' and state:
        # not all rows fit on the card: the exact stage on the nearly tight ones, then every row.  THETA is the solver's, here it means something else.  If it does not come out: the value as it is
        try:
            if os.path.exists(x + '.not0'):
                sys.exit('the value 0 was tried')
            state = x + '.from.npz' if os.path.exists(x + '.from.npz') and os.path.exists(x + '.part.made') else max(state, key=os.path.getmtime)
            for k in range(int(os.environ.get('PARTS', '6'))):                 # rows outside the part that end up violated join the next one
                nxt = x + '.next.npz'
                if os.path.exists(nxt):                      # of the last part, or of a job that was cut off
                    state = nxt
                made = made_from(state)
                if state != nxt and os.path.exists(x + '.part.made') and open(x + '.part.made').read() == made:
                    print('the part of a job that was cut off, and its second phase where it stopped', flush=True)       # hours of the card (2026-12-31): the point after every quarter of an hour is in x.sub.phase2.npz
                else:
                    if os.path.exists(x + '.part.made'):
                        os.remove(x + '.part.made')
                    run('marked_work_exact.py', 'part', g, state, x, THETA=os.environ.get('THETA_PART', '0.05'), MAXROWS=os.environ.get('MAXROWS_PART', '4.5e8'))
                    if os.path.exists(x + '.sub.phase2.npz'):                      # the rows are other ones now
                        os.replace(x + '.sub.phase2.npz', x + '.sub.phase2.old.npz')          # set aside, not deleted: it may be hours of the card
                    if state == nxt:                         # used up; a job that begins again finds the part under the name that it looks for then
                        os.replace(nxt, x + '.from.npz')
                        state = x + '.from.npz'
                        made = made_from(state)
                    with open(x + '.part.made', 'w') as f:
                        f.write(made)
                run('marked_exact.py', x + '.part', x + '.part.npz', x + '.sub', WHOLE='1', THETA='100')
                try:
                    run('marked_work_exact.py', 'whole', g, '-', x, SWEEPS='200')
                    break
                except SystemExit:
                    if not os.path.exists(nxt):
                        raise
            else:
                sys.exit('rows outside the part stay violated')
        except SystemExit as e:
            print(f'not exactly 0: {e}', flush=True)
            open(x + '.not0', 'w').close()
            return bound(sector, g, p, x)
    if not os.path.exists(x + '.exact.npz'):
        run('marked_exact.py', g, p, x)
    if not checked(sector, g, x):
        return
    print(f'exact and checked: eta = 0 on {sector}', flush=True)


if __name__ == '__main__':
    main()
