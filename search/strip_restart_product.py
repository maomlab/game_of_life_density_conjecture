"""B.11/B.2 (2026-12-13): strip certificates that survive restarts.

Iterated core reduction at depth >= 1 drops classes that occur only on transient edges, so boundedly often
per row; but near them the extension skeleton of the smaller set dies.  Run each row pair with the
*restart-on-death* skeleton R(k, g) = step(k, g) if alive else step(start, g): one canonical run per row
pair, shared by the two transitions that read it, so the vertical telescoping holds on any column set.
Restarts happen boundedly often per row, so only cycles without restart edges need mean <= eta, but over
every vertex reachable through restarts (the two copies may restart at different columns).  This builds
that graph (the product of R, restart edges removed before the cycle test) and solves its strip LP.
If eta stays at the plain value, cuts cost O(1) each and the iterated core is a rigorous reduction.

usage: python3 search/strip_restart_product.py DEPTH [EXTRA_HEX ...]   (BASE_CLASSES, COUPLE as in
strip_coupled_eta.py; COMPARE=1 also solves the plain product)"""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402

_orig_build = S.build_product_arrays
_orig_prodsk = S.product_skeleton


def restart_skeleton(sk):
    tab = S.skeleton_table(sk)
    R = np.where(tab >= 0, tab, tab[0][None, :])

    def fn(s, g):
        if s == S.DEAD:
            return S.DEAD
        n = int(R[s, g])
        return S.DEAD if n < 0 else n
    Rs = S.Skeleton(fn, 0, 'restart(' + sk.label + ')')
    Rs.orig_tab = tab
    return Rs


def patched_product_skeleton(*parts):
    return restart_skeleton(_orig_prodsk(*parts))


def patched_build(W, sk):
    PA = _orig_build(W, sk)
    tab = sk.orig_tab
    st = np.array(sk.states, dtype=object)
    korig = np.array([int(x) if x != S.DEAD else -1 for x in st], dtype=np.int64)
    TOP, BOT = S._topbot()
    step = PA.kind == 0
    k0, kk0 = korig[PA.k], korig[PA.kk]
    rs = step & ((tab[k0, TOP[PA.c]] < 0) | (tab[kk0, BOT[PA.c]] < 0))
    keep = ~rs
    print(f'restart product: {PA.nverts} vertices, {PA.nedges} edges, {int(rs.sum())} restart edges removed', flush=True)
    for f in ('src', 'dst', 'kind', 'k', 'kk', 'c', 'chi'):
        setattr(PA, f, getattr(PA, f)[keep])
    return PA


def main():
    depth = int(sys.argv[1])
    extra = [int(x, 16) for x in sys.argv[2:]]
    names = [x for x in os.environ.get('COUPLE', 'rot,flip').split(',') if x]
    t0 = time.time()
    if os.environ.get('COMPARE'):
        L = CE.build(depth, extra, names, t0=t0)
        res = CE.S._linprog(np.r_[1.0, np.zeros(L['nvar'] - 1)], L['A'], L['rhs'], L['lo'], L['hi'], os.environ.get('METHOD', 'highspy-ipm'))
        print(f'plain: eta = {res.x[0] if res.x is not None else None!r} ({res.message}; {time.time() - t0:.0f}s)', flush=True)
    S.product_skeleton = patched_product_skeleton
    S.build_product_arrays = patched_build
    CE.S.product_skeleton = patched_product_skeleton
    CE.S.build_product_arrays = patched_build
    L = CE.build(depth, extra, names, t0=time.time())
    res = CE.S._linprog(np.r_[1.0, np.zeros(L['nvar'] - 1)], L['A'], L['rhs'], L['lo'], L['hi'], os.environ.get('METHOD', 'highspy-ipm'))
    print(f'restart-tolerant: eta = {res.x[0] if res.x is not None else None!r} ({res.message}; {time.time() - t0:.0f}s)', flush=True)


if __name__ == '__main__':
    main()
