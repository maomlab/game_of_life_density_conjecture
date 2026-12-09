"""Asymmetric extension skeletons (2026-12-09): E_a(W) up x E_b(W) down with a != b.  Up alone at depth 4
gives eta = 0.0094 on the 69 classes, up x down at depth 4 gives 0; does a shallower down side suffice?
usage: python3 search/strip_asym_depth.py OUT.jsonl CLASSES.json A B [EXTRA_HEX+..]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def main(out, classes_json, a, b, extra=''):
    a, b = int(a), int(b)
    t0 = time.time()
    cl = [int(r) for r in json.load(open(classes_json))] + [int(x, 16) for x in extra.split('+') if x]
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(cl), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, a, 'up'), S.extension_skeleton(W, b, 'down'))
    S.skeleton_table(sk)
    PA = S.build_product_arrays(W, sk)
    rec = {'classes': os.path.basename(classes_json), 'extra': extra, 'up': a, 'down': b, 'K': int(sk.K),
           'vertices': int(PA.nverts), 'edges': int(PA.nedges), 'seconds_build': round(time.time() - t0)}
    print(rec, flush=True)
    c = S.solve_arrays(PA, method='highspy-ipm')
    ev, ok, _ = S.exact_slack(PA, c.phi, 1 << 30)
    rec.update(lp_eta=float(c.eta), exact_eta=float(ev), certified=bool(ok), seconds=round(time.time() - t0))
    print(rec, flush=True)
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])
