"""F.1 (2026-12-11): which window classes c can appear with positive frequency next to a base union A?

For each class c: the depth-d product graph of A + c (up x down extension skeletons, no word factor)
restricted to its cycles, and the number of cycle edges that read a window of class c.

If that number is 0, c has frequency 0 in every A + c strip configuration, at every width: a strip
transition is a walk from the start to the terminal of the product graph, and it passes each edge that
lies on no cycle at most once, so c's windows occur a bounded number of times per row transition,
independently of the width.  This is a property of the configurations, so it holds at every depth
(and with any word factor, whose product graph projects onto this one); a class that drops off the
cycles at a small depth needs no LP.  It says nothing about c together with other classes outside A.

usage: [CL=0x...,0x...] python3 search/strip_cycle_filter.py DEPTH OUT.jsonl BASE_CLASSES.json [CLASSES.json]
(resumable: classes already in OUT are skipped)."""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
from strip_kappa_triage import letters_of  # noqa: E402


def on_cycles(base, c, depth):
    t0 = time.time()
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(base + [c]), adm)
    Wc = np.intersect1d(pairwin.class_members([c]), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    S.skeleton_table(sk)
    PA = S.build_product_arrays(W, sk)
    n = PA.nverts
    st = np.flatnonzero(PA.kind == 0)
    s0, d0 = PA.src[st], PA.dst[st]
    _, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (s0, d0)), shape=(n, n)),
                                  directed=True, connection='strong')
    sz = np.bincount(lab)
    st = st[(lab[s0] == lab[d0]) & ((sz[lab[s0]] > 1) | (s0 == d0))]
    trip = ((PA.va[PA.src[st]].astype(np.int64) << 12) | (PA.vb[PA.src[st]].astype(np.int64) << 6)
            | PA.c[st].astype(np.int64))
    inc = (PA.chi[st] != 127) & np.isin(trip, letters_of(Wc))
    return {'class': f'0x{c:05x}', 'nbase': len(base), 'depth': depth, 'K': int(sk.K), 'nverts': int(n),
            'cycle_edges': int(len(st)), 'cycle_edges_c': int(inc.sum()), 'seconds': round(time.time() - t0, 1)}


def main():
    depth, out, base_path = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    base = [int(c) for c in json.load(open(base_path))]
    if os.environ.get('CL'):
        classes = [int(c, 16) for c in os.environ['CL'].split(',')]
    else:
        classes = [int(c) for c in json.load(open(sys.argv[4]))]
    done = {json.loads(line)['class'] for line in open(out)} if os.path.exists(out) else set()
    for c in classes:
        if f'0x{c:05x}' in done:
            continue
        rec = on_cycles(base, c, depth)
        print(json.dumps(rec), flush=True)
        with open(out, 'a') as fh:
            fh.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main()
