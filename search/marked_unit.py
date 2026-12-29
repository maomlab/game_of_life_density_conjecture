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
    """the potentials of the exact stage for search/marked_check.py: by pairs of states, for every vertex and its flip, in its units"""
    import marked_check as MC
    T = np.load(g + '.table.npz')
    key, h = np.fromfile(g + '.key', dtype=np.uint64).astype(np.int64), np.fromfile(x + '.h', dtype=np.int64) * 840
    k, q = (key >> 25) & 0x1FFFFFF, key & 0x1FFFFFF
    silent = (T['last'] >> 20 & 1) == 1
    m = MC.check_flip(T['tab'], silent, T['kind'], np.zeros(T['tab'].shape, dtype=np.int64))
    np.stack([np.concatenate([k << 25 | q, m[q] << 25 | m[k]]), np.concatenate([h, h])], axis=1).tofile(out)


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
    if not os.path.exists(x + '.checked'):
        hint(g, x, x + '.hint')
        run('marked_check.py', x + '.exact.npz', g + '.table.npz', sector, x + '.w', H0=x + '.hint', LOG2CAP=os.environ.get('CHECK_LOG2CAP', '30'), MAXSW='20000')
        open(x + '.checked', 'w').close()
    Z = np.load(x + '.exact.npz')
    print(f'exact and checked: density <= {0.5 + int(Z["eta_num"]) / int(Z["D"]) / 2:.9f} on {sector}', flush=True)


def main():
    out, table, cert, sector = sys.argv[1:5]
    os.makedirs(out, exist_ok=True)
    g, p, x = graph(out, table, sector), f'{out}/point.npz', f'{out}/x'
    if not os.path.exists(p):
        run('marked_lp.py', g, p, CKPT=f'{out}/ckpt.npz', **(dict(SEA_CERT=cert, SEA_TABLE=table) if cert != '-' else {}))
    finish(sector, g, p, x)


def finish(sector, g, p, x):
    """from a solved point to a checked certificate, whether its value is 0 or not"""
    Z = np.load(p)
    eta, dual = float(Z['eta']), float(Z['dual'])
    print(f'eta = {eta!r} (dual {dual!r}, kkt {float(Z["kkt"]):.1e})', flush=True)
    if os.environ.get('BLOCKS'):
        return print('only the rows of the blocks in BLOCKS were solved: a floor for the whole programme, not a certificate for a set of windows', flush=True)
    if max(eta, dual) > float(os.environ.get('ETA_STOP', '5e-5')):
        return bound(sector, g, p, x)
    if not os.path.exists(x + '.exact.npz') and os.environ.get('ROWGEN', '0') == '1' and os.path.exists(os.path.dirname(x) + '/last.npz'):
        run('marked_work_exact.py', 'part', g, os.path.dirname(x) + '/last.npz', x)      # not all rows fit on the card: the exact stage on the nearly tight ones, then every row
        run('marked_exact.py', x + '.part', x + '.part.npz', x + '.sub', WHOLE='1')
        run('marked_work_exact.py', 'whole', g, '-', x)
    if not os.path.exists(x + '.exact.npz'):
        run('marked_exact.py', g, p, x)
    if not os.path.exists(x + '.checked'):
        hint(g, x, x + '.hint')
        run('marked_check.py', x + '.exact.npz', g + '.table.npz', sector, x + '.w', H0=x + '.hint', LOG2CAP=os.environ.get('CHECK_LOG2CAP', '30'), MAXSW='20000')
        open(x + '.checked', 'w').close()
    print(f'exact and checked: eta = 0 on {sector}', flush=True)


if __name__ == '__main__':
    main()
