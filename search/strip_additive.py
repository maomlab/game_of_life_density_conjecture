"""Additive certificates ([SG] U.3, thm:additive; 2026-12-24): several relaxations that share the class frequencies.

The coupled LP of search/strip_coupled_eta.py for each of m skeletons on the same window set W; the excess is split
as chi = c_1 + ... + c_m with c_i a function of the window class (the coupling columns make every finer weight
equivalent to one), and sum eta_i is minimized.  By LP duality the value is the maximum of chi . p over the class
frequencies p that all m relaxations allow, so it lies between the value of the product skeleton and the least of the
separate values, and the sizes add.  Every split proves density <= 1/2 + (sum eta_i)/2.

    BASE_CLASSES=W.json [SYM=1] [METHOD=..] python3 search/strip_additive.py "ENV1" "ENV2" [...]

ENVi: the variables of one skeleton for strip_coupled_eta.build, space separated, with DEPTH=d, e.g.
"DEPTH=1 SKEL_CLASSES=a.json CASCADE=1 FORBID=5".
"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402

SKEL_VARS = ('SKEL_CLASSES', 'CASCADE', 'SUFFIX', 'SUFFIX_X', 'RECENCY', 'FORBID', 'FORBID_SPLIT', 'WORDS', 'SKEL2_CLASSES',
             'SKEL2_DEPTH')


def row_classes(L):
    """The class of the window each LP row reads (-1: none)."""
    PA, E = L['PA'], L['E']
    ct = pairwin.canon_table()
    lut = np.full(1 << 18, -1, dtype=np.int64)
    for w in map(int, L['W']):
        l_, m_, r_ = S.window_letters(w)
        lut[(l_ << 12) | (m_ << 6) | r_] = ct[w]
    s = PA.src[E]
    cl = lut[(PA.va[s].astype(np.int64) << 12) | (PA.vb[s].astype(np.int64) << 6) | PA.c[E].astype(np.int64)]
    return np.where(L['hasx'], cl, -1)


def main():
    t0 = time.time()
    names = ['rot', 'flip']
    Ls = []
    for spec in sys.argv[1:]:
        kv = dict(x.split('=', 1) for x in spec.split())
        for v in SKEL_VARS:
            os.environ.pop(v, None)
        d = int(kv.pop('DEPTH'))
        os.environ.update(kv)
        L = CE.build(d, [], names, t0=t0, fold=bool(os.environ.get('SYM')))
        Ls.append((L, row_classes(L)))
    reps = np.unique(np.concatenate([c[c >= 0] for _, c in Ls]))
    nc = len(reps)
    blocks, rhs, lo, hi, cost = [], [], [], [], []
    m = len(Ls)
    for i, (L, cl) in enumerate(Ls):
        # row: A_i x_i <= -(weight).  weight_1 = chi - c_2 - ... - c_m, weight_i = c_i for i > 1
        hx = np.flatnonzero(cl >= 0)
        C = sp.csr_matrix((np.ones(len(hx)), (hx, np.searchsorted(reps, cl[hx]))), shape=(len(cl), nc))
        row = [None] * (2 * m - 1)
        for j in range(m):
            row[j] = L['A'] if j == i else sp.csr_matrix((len(cl), Ls[j][0]['A'].shape[1]))
        for j in range(1, m):
            row[m + j - 1] = -C if i == 0 else (C if j == i else sp.csr_matrix((len(cl), nc)))
        blocks.append(row)
        rhs.append(L['rhs'] if i == 0 else np.zeros(len(cl)))
        lo.append(L['lo'])
        hi.append(L['hi'])
        c_ = np.zeros(L['A'].shape[1])
        c_[0] = 1.0
        cost.append(c_)
    # per summand: c_i is determined up to a constant that eta_i absorbs; fix it on the first class
    clo, chi_ = np.full((m - 1) * nc, -1e2), np.full((m - 1) * nc, 1e2)
    clo[::nc] = chi_[::nc] = 0.0
    lo, hi = np.concatenate(lo + [clo]), np.concatenate(hi + [chi_])
    off = np.cumsum([0] + [L['A'].shape[1] for L, _ in Ls])
    lo[off[:-1]], hi[off[:-1]] = -1e2, 1e2
    A = sp.bmat(blocks, format='csr')
    c = np.concatenate(cost + [np.zeros((m - 1) * nc)])
    print(f'ADDITIVE: {m} summands, {A.shape[0]} rows, {A.shape[1]} columns, {nc} classes ({time.time() - t0:.0f}s)', flush=True)
    res = S._linprog(c, A, np.concatenate(rhs), lo, hi, os.environ.get('METHOD', 'highspy-ipm'))
    x = np.asarray(res.x)
    print(f'additive eta = {float(c @ x)!r} (summands {[round(float(x[o]), 7) for o in off[:-1]]}; {res.message}; '
          f'{time.time() - t0:.0f}s)', flush=True)


if __name__ == '__main__':
    main()
