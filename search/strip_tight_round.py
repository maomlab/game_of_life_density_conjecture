"""Exact eta = 0 by rounding onto the tight subspace (compute roadmap G.3, prop:round; 2026-12-05).

From a saved LP solution (phi) on the product graph of a skeleton: (1) the exact slack of phi rounded
to 1/D (strips.exact_slack: Howard + integer Bellman-Ford); (2) the tight subgraph T^: edges tight
for the confirming potentials that lie on cycles of the tight graph (strongly connected components);
(3) report its size, as the input to an exact solve of the T^-cycle equations.
usage: python3 search/strip_tight_round.py NAME DEPTH IN.npz [LOG2D]"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402


def main(name, depth, inp, log2d=30):
    t0 = time.time()
    W = S.window_set(name)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    P = S.build_product(W, sk)
    print(f'{name} depth {depth}: K={sk.K} verts={P.nverts} edges={len(P.edges)} ({time.time() - t0:.0f}s)', flush=True)
    phi = np.load(inp)['phi']
    D = 1 << log2d
    eta, ok, ex = S.exact_slack(P, phi, D, potentials=True)
    print(f'exact slack of phi on the 2^-{log2d} grid: {eta} = {float(eta):.3e}, certified {ok} '
          f'(optimal cycle length {ex["L"]}) ({time.time() - t0:.0f}s)', flush=True)
    s_, t_, w_ = ex['edges']
    tight = ex['tight']
    n = P.nverts
    G = sp.csr_matrix((np.ones(int(tight.sum())), (s_[tight], t_[tight])), shape=(n, n))
    ncomp, lab = connected_components(G, directed=True, connection='strong')
    sizes = np.bincount(lab, minlength=ncomp)
    oncyc = (sizes[lab[s_]] > 1) & (lab[s_] == lab[t_]) & tight
    selfloop = tight & (s_ == t_)
    T = oncyc | selfloop
    print(f'tight edges {int(tight.sum())}; on tight cycles (T^) {int(T.sum())} edges, '
          f'{len(set(s_[T]) | set(t_[T]))} vertices, {int((sizes > 1).sum())} nontrivial SCCs', flush=True)
    np.savez_compressed(inp.replace('.npz', '_tight.npz'), T=np.flatnonzero(T), s=s_, t=t_, w=w_, h=ex['h'])


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), sys.argv[3], *(int(x) for x in sys.argv[4:5]))
