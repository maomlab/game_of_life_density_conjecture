"""B.3 follow-up (2026-12-13): which windows does a coupled certificate need?  The coupled LP of
search/strip_coupled_eta.py at a fixed eta, minimizing the L1 norm of the coupling functions g_T
(u >= |g|).  A sparse optimum says how few coupling columns a large certificate (the cluster pipeline)
would need, and which window classes carry them.

usage: [ETA=0] [COUPLE=rot,flip] [BASE_CLASSES=...] [SAVE=g.npz] python3 search/strip_coupled_sparse.py DEPTH [CLASS_HEX+...]"""
import os
import sys
import time
from collections import Counter
from fractions import Fraction

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta  # noqa: E402


def main():
    t0 = time.time()
    depth = int(sys.argv[1])
    extra = [int(c, 16) for c in sys.argv[2].split('+')] if len(sys.argv) > 2 and sys.argv[2] else []
    names = [c for c in os.environ.get('COUPLE', 'rot,flip').split(',') if c]
    L = strip_coupled_eta.build(depth, extra, names, t0=t0)
    A, rhs, lo, hi, o_g, nvar = L['A'], L['rhs'], L['lo'].copy(), L['hi'].copy(), L['o_g'], L['nvar']
    eta = float(Fraction(os.environ.get('ETA', '0')))
    lo[0] = hi[0] = eta
    ng = nvar - o_g
    # u_j >= g_j and u_j >= -g_j:  g_j - u_j <= 0, -g_j - u_j <= 0
    I = sp.identity(ng, format='csr')
    Z = sp.csr_matrix((ng, o_g))
    B = sp.vstack([sp.hstack([Z, I, -I]), sp.hstack([Z, -I, -I])]).tocsr()
    A2 = sp.vstack([sp.hstack([A, sp.csr_matrix((A.shape[0], ng))]), B]).tocsr()
    rhs2 = np.concatenate([rhs, np.zeros(2 * ng)])
    lo2, hi2 = np.concatenate([lo, np.zeros(ng)]), np.concatenate([hi, np.full(ng, 1e3)])
    c = np.concatenate([np.zeros(nvar), np.ones(ng)])
    res = S._linprog(c, A2, rhs2, lo2, hi2, os.environ.get('METHOD', 'highspy-ipmx'))
    print(f'L1 LP (eta = {eta}): {res.message}; objective {float(c @ np.asarray(res.x)) if res.x is not None else None} ({time.time() - t0:.0f}s)', flush=True)
    if res.x is None:
        sys.exit(1)
    g = np.asarray(res.x)[o_g:nvar]
    Wc = np.asarray(L['W'], dtype=np.int64)
    if os.environ.get('SAVE'):
        np.savez_compressed(os.environ['SAVE'], g=g, W=Wc, names=np.array(names), eta=eta, depth=depth,
                            classes=np.array(L['classes']))
    can = pairwin.canon_table()
    for ti, name in enumerate(names):
        gi = g[ti * len(Wc):(ti + 1) * len(Wc)]
        nz = np.flatnonzero(np.abs(gi) > 1e-7)
        cls = Counter(int(can[int(Wc[j])]) for j in nz)
        print(f'{name}: {len(nz)} of {len(Wc)} window codes with |g| > 1e-7 (sum |g| {np.abs(gi).sum():.4f}); '
              f'classes: {", ".join(f"{k:05x}:{v}" for k, v in cls.most_common(12))}', flush=True)


if __name__ == '__main__':
    main()
