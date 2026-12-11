"""Which window classes can lie on a cycle of the plain window graph together with an allowed set (F.1,
2026-12-11)?  The depth-0 strip graph of a window set W: vertices letter pairs (l, m), an edge (l, m) -> (m, r)
for each window of W with letters (l, m, r).  A class c whose windows lie on no cycle of the graph of
A + c has frequency 0 in every periodic strip configuration with windows in A + c, at every extension depth
(extension skeletons only remove edges).  Prints one JSON line per class: on_cycle (bool), number of c edges
on cycles.
usage: python3 search/strip_class_cycles0.py OUT.jsonl [ALLOWED_SET (A3)]"""
import json
import os
import sys

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import allowed, pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def triples(codes):
    return np.array([S.window_letters(int(w)) for w in codes], dtype=np.int64).reshape(-1, 3)


def main(out, name='A3'):
    adm = pairwin.admissible_table()
    A = np.flatnonzero(allowed.allowed_table(name))
    tA = triples(A)
    with open(out, 'w') as f:
        for c in map(int, allowed.glue_classes(name)):
            Wc = np.intersect1d(pairwin.class_members([c]), np.flatnonzero(adm))
            tc = triples(Wc)
            t = np.vstack([tA, tc])
            src, dst = t[:, 0] * 64 + t[:, 1], t[:, 1] * 64 + t[:, 2]
            n = 64 * 64
            _, lab = connected_components(sp.csr_matrix((np.ones(len(t)), (src, dst)), shape=(n, n)),
                                          directed=True, connection='strong')
            sz = np.bincount(lab, minlength=n)
            oncyc = (lab[src] == lab[dst]) & ((sz[lab[src]] > 1) | (src == dst))
            k = int(oncyc[len(tA):].sum())
            f.write(json.dumps({'class': f'0x{c:05x}', 'base': name, 'windows': len(Wc), 'c_edges_on_cycles': k,
                                'on_cycle': k > 0}) + '\n')


if __name__ == '__main__':
    main(*sys.argv[1:])
