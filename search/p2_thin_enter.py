"""Which single glue class raises the restricted thin LP?

For a base motif set M and every glue class X (up to the 16 symmetries), solve the 3 x k thin LP
restricted to the allowed windows plus M + {X} (free potentials, interior point) and report the
classes whose value exceeds that of M alone.  With M the support of a full LP at a smaller window
this lists the motifs the relaxation can add one at a time at the next window.
usage: K=5 BASE=0x..,0x.. [PROCS=4] python3 p2_thin_enter.py   (run from search/; writes
       logs/p2_thin_enter_3K.json)"""
import json
import os
import time
from multiprocessing import Pool
import numpy as np
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, words_of, solve

K = int(os.environ.get('K', '5'))
BASE = [int(c, 16) for c in os.environ['BASE'].split(',')]
W3, OK, ADM = tables()
CANON = canon_table()
CODE = row_codes()
GLUE3 = ADM[CODE] & ~OK[CODE]


def value(M):
    good = ADM[CODE] & (OK[CODE] | np.isin(CANON[CODE], np.array(sorted(M))))
    return solve(words_of(good, K), GLUE3, 'value')[0]


def one(x):
    return x, value(BASE + [x])


def main():
    t0 = time.time()
    v0 = value(BASE)
    classes = sorted(set(np.unique(CANON[np.flatnonzero(ADM & ~OK)]).tolist()) - set(BASE))
    print(f"3x{K}: base {len(BASE)} classes, value {v0:.6f}; screening {len(classes)} classes", flush=True)
    with Pool(int(os.environ.get('PROCS', '4'))) as p:
        res = p.map(one, classes, chunksize=8)
    up = sorted([(x, v) for x, v in res if v > v0 + 1e-7], key=lambda t: -t[1])
    print(f"{len(up)} classes raise the value ({time.time() - t0:.0f}s):", flush=True)
    for x, v in up[:40]:
        print(f"  {x:#07x}: {v:.6f} (+{v - v0:.2e})", flush=True)
    json.dump({'K': K, 'base': BASE, 'value': v0, 'up': [[int(x), float(v)] for x, v in up]},
              open(f'logs/p2_thin_enter_3{K}.json', 'w'))


if __name__ == '__main__':
    main()
