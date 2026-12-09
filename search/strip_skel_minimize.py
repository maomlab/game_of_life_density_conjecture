"""Roadmap S.3 (2026-12-09): how much does Moore minimization shrink the depth-d product skeleton
E_d(up) x E_d(down) of a union, for the intersection language "the row pair extends both ways"?
The product runs the two minimal automata side by side and is not itself minimal.  Merging states
with the same future keeps the pruning but loses memory, so eta* can only rise [CR lem:lift]; the
LP decides whether eta = 0 survives.
usage: [DEPTH=4] python3 search/strip_skel_minimize.py OUT.jsonl CLASSES.json [EXTRA_HEX+...]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def moore(T):
    """T: (K, 16) next-state table, -1 = dead.  Returns (number of classes, class of each state);
    the dead state is class 0 (implicit)."""
    K = T.shape[0]
    cls = np.ones(K, dtype=np.int64)              # all live states together; dead = 0
    ncls = 2
    while True:
        nxt = np.where(T >= 0, cls[np.maximum(T, 0)], 0)
        sig = np.concatenate([cls[:, None], nxt], axis=1)
        _, new = np.unique(sig, axis=0, return_inverse=True)
        new = new.ravel() + 1
        n = int(new.max()) + 1
        if n == ncls:
            return n - 1, new
        cls, ncls = new, n


def main(out, classes_json, extra=''):
    t0 = time.time()
    depth = int(os.environ.get('DEPTH', '4'))
    base = [int(r) for r in json.load(open(classes_json))]
    cl = base + [int(x, 16) for x in extra.split('+') if x]
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(cl), adm)
    up, dn = S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down')
    sk = S.product_skeleton(up, dn)
    T = S.skeleton_table(sk)
    t1 = time.time() - t0
    Tu, Td = S.skeleton_table(up), S.skeleton_table(dn)
    mu, _ = moore(Tu)
    md, _ = moore(Td)
    mp, _ = moore(T)
    rec = {'classes': os.path.basename(classes_json), 'extra': extra, 'depth': depth, 'nwin': int(len(W)),
           'up': int(up.K), 'up_min': mu, 'down': int(dn.K), 'down_min': md, 'K': int(sk.K), 'K_min': mp,
           'seconds_build': round(t1), 'seconds': round(time.time() - t0)}
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main(*sys.argv[1:])
