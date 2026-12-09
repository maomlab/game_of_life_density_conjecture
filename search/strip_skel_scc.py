"""SCC structure of a union's product skeleton E_d(up) x E_d(down) (2026-12-09): every product cycle
projects to a closed walk of the skeleton, so the eta = 0 LP decouples across the skeleton's strongly
connected components (a letter potential phi(k, g) only meets cycles inside k's component).
usage: [DEPTH=4] python3 search/strip_skel_scc.py OUT.jsonl CLASSES.json [EXTRA_HEX+...]"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def main(out, classes_json, extra=''):
    t0 = time.time()
    depth = int(os.environ.get('DEPTH', '4'))
    cl = [int(r) for r in json.load(open(classes_json))] + [int(x, 16) for x in extra.split('+') if x]
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(cl), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    T = S.skeleton_table(sk)
    K = T.shape[0]
    src = np.repeat(np.arange(K), 16)
    dst = T.ravel()
    ok = dst >= 0
    G = sp.csr_matrix((np.ones(int(ok.sum())), (src[ok], dst[ok])), shape=(K, K))
    nc, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab, minlength=nc)
    cyc = sz > 1
    selfl = np.zeros(nc, dtype=bool)
    sl = ok & (src == dst)
    selfl[lab[src[sl]]] = True
    nontriv = cyc | selfl
    big = np.sort(sz[nontriv])[::-1]
    rec = {'classes': os.path.basename(classes_json), 'extra': extra, 'depth': depth, 'K': int(K),
           'scc_nontrivial': int(nontriv.sum()), 'states_on_cycles': int(sz[nontriv].sum()),
           'largest': [int(x) for x in big[:8]], 'seconds': round(time.time() - t0)}
    print(json.dumps(rec), flush=True)
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])
