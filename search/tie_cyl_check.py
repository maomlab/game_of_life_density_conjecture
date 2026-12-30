"""A tie in time against every configuration of vertical period N (ROADMAP H.7): csrc/tie_cyl_check.c on the tie of results/tie-cylinders, for a unit on the cluster.
usage: tie_cyl_check.py OUT N SLOTS        13 bytes a slot; no state is saved: a job that is cut off begins again.  The end is 0 only if the tie holds"""
import os
import subprocess
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG             # noqa: E402

if __name__ == '__main__':
    out, n, slots = sys.argv[1:4]
    os.makedirs(out, exist_ok=True)
    np.load(os.path.join(MG.ROOT, 'results', 'tie-cylinders', os.environ.get('TIE_FILE', 'tie345.npz')))['T'].astype(np.int32).tofile(f'{out}/T')
    with open(f'{out}/check{n}.log', 'w') as f, subprocess.Popen([MG.binary('tie_cyl_check'), f'{out}/T', n, slots], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as p:
        for line in p.stdout:
            print(line, end='', flush=True)
            f.write(line)
            f.flush()
    sys.exit(p.returncode)
