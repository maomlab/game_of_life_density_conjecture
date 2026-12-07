"""Skeleton sizes (depth-4 up, down and product extension skeletons) of BASE_CLASSES + one class, for
each given class: finds the classes that blow up the product skeleton of a union  (2026-12-07).
usage: BASE_CLASSES=...json python3 search/strip_skel_size.py OUT.jsonl CLASS_HEX ..."""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
adm = np.flatnonzero(pairwin.admissible_table())
depth = int(os.environ.get('DEPTH', '4'))
for x in sys.argv[2:]:
    t0 = time.time()
    cl = [int(y, 16) for y in x.split('+')]
    W = np.intersect1d(pairwin.class_members(base + cl), adm)
    up, dn = S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down')
    sk = S.product_skeleton(up, dn)
    S.skeleton_table(sk)                    # the skeleton is explored lazily: K counts states seen
    rec = {'class': x, 'nwin': int(len(W)), 'up': int(up.K), 'down': int(dn.K), 'K': int(sk.K),
           'seconds': round(time.time() - t0)}
    with open(sys.argv[1], 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps(rec), flush=True)
