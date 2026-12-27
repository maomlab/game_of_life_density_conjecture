"""Every period, all windows, one LP (2026-12-27, ROADMAP P.2): the closed period-2 table as the sea, left two letters before a defect, three letters at defects.

Makes the graph (csrc/marked_orbits.c, 4.57e9 rows and 211 M vertices on all windows; about 45 GB of memory, 25 GB of files), then solves it on one card (17 bytes a row, 64 a vertex: 92 GB),
starting the sea from the period-2 certificate.  Both steps are kept when they are done; a solve that is cut off goes on from its checkpoint.

usage: marked_unit.py OUT SEA_TABLE.npz SEA_CERT.npz SECTOR.npy|all        env LOG2CAP and those of marked_lp.py"""
import os
import subprocess
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402
import marked_sea as MS               # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    out, table, cert, sector = sys.argv[1:5]
    os.makedirs(out, exist_ok=True)
    g = f'{out}/g'
    if not os.path.exists(g + '.built'):
        T = MS.drop_table(np.load(table)['tab'], log=lambda m: print(m, flush=True))
        MG.save(T, g + '.table.npz')
        MG.build(T, MG.window_bits(sector), g, int(os.environ.get('LOG2CAP', '29')))
        open(g + '.built', 'w').close()
        del T
    nv, ne = np.fromfile(g + '.meta', dtype=np.int64)
    print(f'graph: {nv} vertices, {ne} rows', flush=True)
    if os.path.exists(f'{out}/point.npz'):
        print(f'eta = {float(np.load(f"{out}/point.npz")["eta"])!r} (solved before)', flush=True)
        return
    env = {'CKPT': f'{out}/ckpt.npz', 'SEA_CERT': cert, 'SEA_TABLE': table}
    if subprocess.run([sys.executable, f'{HERE}/marked_lp.py', g, f'{out}/point.npz'], env={**os.environ, **env}).returncode:
        sys.exit('the solve failed')


if __name__ == '__main__':
    main()
