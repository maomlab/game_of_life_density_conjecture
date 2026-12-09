"""Roadmap S.3 (2026-12-09): does eta = 0 survive Moore minimization of the product skeleton?
Builds E_d(up) x E_d(down) for a window set, merges product states with the same future (same
rejections after every word; search/strip_skel_minimize.moore), and solves the uncoupled strip LP
(min eta, floating, HiGHS IPM) on the minimized skeleton; the exact cycle-mean slack of its phi on
the 2^-30 grid is an upper bound.  Merging keeps the pruning (the same row pairs are rejected), so
the certificate stays sound; it loses memory, so eta can only rise.
usage: [DEPTH=4] python3 search/strip_min_lp.py OUT.jsonl CLASSES.json [EXTRA_HEX+...]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
from strip_skel_minimize import moore  # noqa: E402


def minimized_skeleton(T):
    """A Skeleton on the Moore classes of the table T (K, 16; -1 = reject)."""
    _, cls = moore(T)
    K = T.shape[0]
    nc = int(cls.max()) + 1
    tab = np.full((nc, 16), -1, dtype=np.int64)
    nxt = np.where(T >= 0, cls[np.maximum(T, 0)], 0)
    tab[cls] = nxt                                  # consistent within a class by construction
    start = int(cls[0])

    def fn(s, g):
        if s == S.DEAD:
            return S.DEAD
        n = int(tab[s, g])
        return S.DEAD if n == 0 else n
    return S.Skeleton(fn, start, 'min')


def main(out, classes_json, extra=''):
    t0 = time.time()
    depth = int(os.environ.get('DEPTH', '4'))
    cl = [int(r) for r in json.load(open(classes_json))] + [int(x, 16) for x in extra.split('+') if x]
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(cl), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    T = S.skeleton_table(sk)
    msk = minimized_skeleton(T)
    S.skeleton_table(msk)
    print(f'K {sk.K} -> {msk.K} ({time.time() - t0:.0f}s)', flush=True)
    rec = {'classes': os.path.basename(classes_json), 'extra': extra, 'depth': depth, 'K': int(sk.K), 'K_min': int(msk.K)}
    for name, s in (('min', msk),) + ((('full', sk),) if os.environ.get('FULL') else ()):
        t1 = time.time()
        PA = S.build_product_arrays(W, s)
        c = S.solve_arrays(PA, method='highspy-ipm')
        ev, ok, _ = S.exact_slack(PA, c.phi, 1 << 30)
        rec[name] = {'vertices': int(PA.nverts), 'edges': int(PA.nedges), 'lp_eta': float(c.eta),
                     'exact_eta': float(ev) if ev is not None else None, 'certified': bool(ok),
                     'seconds': round(time.time() - t1)}
        print(name, rec[name], flush=True)
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])
