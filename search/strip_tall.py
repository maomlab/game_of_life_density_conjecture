"""Taller strips (ROADMAP item 11 (b), 2026-12-15): the strip LP on bands of four rows.

The ordinary strip LP (src/gol_density/strips.py) reads the windows centred on row i (rows i-1..i+1) as a
word of column letters (3 cells x 2 generations, 6 bits) and telescopes potentials of the row pairs
(i-1, i) and (i, i+1) (pair codes, 4 bits).  Here the band is rows i-1..i+2: the letters are columns of 4
cells x 2 generations (8 bits, bit (r + 1) + 4 t for row r in -1..2, generation t), every column triple
(a, b, d) carries the upper window (rows -1..1, centred on row i) and the lower window (rows 0..2, centred
on row i + 1), both required in the window set W, and the potentials are functions of the row triples
(i-1, i, i+1) (top) and (i, i+1, i+2) (bottom): 6-bit codes, the ordinary letters.  The excess and the
coupling term are those of the upper window only, so summing the band inequalities over i counts every
window once and telescopes the triple potentials.  An ordinary certificate lifts (phi of a triple := phi of
its pair), so eta here is at most the ordinary eta at the same skeleton.

Depth 0 (constant skeleton) only: vertices are the letter pairs (a, b), edges the admissible column
triples.  LP (minimize eta):
    h(b, d) - h(a, b) + phi(TOP3 d) - phi(BOT3 d) - eta + c(w_up) <= -chi(w_up)
with c the coupling (strip_cpl: zero sum on every class, constant on swap/vflip orbits) when COUPLE=1.

usage: [COUPLE=1] [METHOD=highspy-ipm] python3 search/strip_tall.py CLASSES.json
"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_cpl  # noqa: E402

t0 = time.time()


def log(m):
    print(f'[{time.time() - t0:6.0f}s] {m}', flush=True)


def win_code(cols, r0):
    """The pair-window code (pairwin layout) of three tall letters, rows r0-1..r0+1 (r0 = 0: upper, 1: lower)."""
    code = np.zeros(len(cols[0]), dtype=np.int64)
    for ci, col in enumerate(cols):          # column offset i = ci - 1
        for j in (-1, 0, 1):                 # row offset in the window
            for t in (0, 1):
                bit = (col >> ((j + r0 + 1) + 4 * t)) & 1
                code |= bit.astype(np.int64) << pairwin.bit_index(ci - 1, j, t)
    return code


def main(classes):
    cl = [int(c) for c in json.load(open(classes))]
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(cl), adm)
    inW = np.zeros(1 << 18, dtype=bool)
    inW[W] = True
    log(f'{len(cl)} classes, {len(W)} windows')
    # extend every upper window (rows -1..1) by a fourth row (2): 3 cells x 2 generations = 64 choices
    ups = np.repeat(W, 64)
    ext = np.tile(np.arange(64, dtype=np.int64), len(W))
    cols = []
    for ci in range(3):
        col = np.zeros(len(ups), dtype=np.int64)
        for j in (-1, 0, 1):
            for t in (0, 1):
                col |= ((ups >> pairwin.bit_index(ci - 1, j, t)) & 1) << ((j + 1) + 4 * t)
        for t in (0, 1):                     # row 2: bit ci + 3 t of ext
            col |= ((ext >> (ci + 3 * t)) & 1) << (3 + 4 * t)
        cols.append(col)
    low = win_code(cols, 1)
    ok = inW[low]
    a, b, d = (c[ok] for c in cols)
    wup, wlow = ups[ok], low[ok]
    log(f'tall windows: {ok.sum()} of {len(ups)} extensions ({ok.sum() / len(W):.2f} per window)')
    assert np.array_equal(win_code([a, b, d], 0), wup)
    # vertices: letter pairs (a, b) and (b, d)
    va = a * 256 + b
    vb = b * 256 + d
    keys, inv = np.unique(np.r_[va, vb], return_inverse=True)
    src, dst = inv[:len(va)], inv[len(va):]
    nv = len(keys)
    # strongly connected part only (cycle constraints)
    from scipy.sparse.csgraph import connected_components
    G = sp.csr_matrix((np.ones(len(src)), (src, dst)), shape=(nv, nv))
    ncomp, lab = connected_components(G, directed=True, connection='strong')
    oncyc = lab[src] == lab[dst]
    log(f'{nv} letter pairs, {len(src)} edges, {int(oncyc.sum())} on cycles ({ncomp} strong components)')
    src, dst, a, b, d, wup = src[oncyc], dst[oncyc], a[oncyc], b[oncyc], d[oncyc], wup[oncyc]
    # excess of the upper window's centre cell (row 0 of the middle letter: bits 1 and 5)
    c0, c1 = (b >> 1) & 1, (b >> 5) & 1
    chi = np.where((c0 == 1) & (c1 == 1), 1, np.where((c0 == 0) & (c1 == 0), -1, 0)).astype(float)
    # row triples of the new letter d: top = rows -1..1, bottom = rows 0..2, as ordinary 6-bit letters
    def triple(x, r0):
        out = np.zeros(len(x), dtype=np.int64)
        for j in (-1, 0, 1):
            for t in (0, 1):
                out |= ((x >> ((j + r0 + 1) + 4 * t)) & 1) << ((j + 1) + 3 * t)
        return out
    top3, bot3 = triple(d, 0), triple(d, 1)
    m = len(src)
    used_v, vcol = np.unique(np.r_[src, dst], return_inverse=True)
    nh = len(used_v)
    o_h, o_phi = 1, 1 + nh
    nvar = o_phi + 64
    hs, ht = vcol[:m], vcol[m:]
    rows = np.arange(m)
    # h(t) - h(s) + phi(top3) - phi(bot3) - eta + c(w) <= -chi
    A = sp.csr_matrix((np.r_[np.ones(m), -np.ones(m), np.ones(m), -np.ones(m), -np.ones(m)],
                       (np.r_[rows, rows, rows, rows, rows],
                        np.r_[o_h + ht, o_h + hs, o_phi + top3, o_phi + bot3, np.zeros(m, dtype=np.int64)])),
                      shape=(m, nvar))
    names = 'none'
    if os.environ.get('COUPLE'):
        CPL = strip_cpl.coupling_basis(W)
        pos = np.searchsorted(W, wup)
        assert np.array_equal(W[pos], wup)
        Uc = CPL['U'].tocsr()[pos]
        A = sp.hstack([A, Uc]).tocsr()
        nvar += CPL['nu']
        names = f'{CPL["nu"]} coupling unknowns'
    lo, hi = np.full(nvar, -1e4), np.full(nvar, 1e4)
    lo[0], hi[0] = -1.0, 1.0
    lo[o_h] = hi[o_h] = 0.0
    lo[o_phi] = hi[o_phi] = 0.0
    cvec = np.zeros(nvar)
    cvec[0] = 1.0
    log(f'LP: {A.shape[0]} rows, {nvar} columns, coupling {names}')
    res = S._linprog(cvec, A, -chi, lo, hi, os.environ.get('METHOD', 'highspy-ipm'))
    eta = float(res.x[0]) if res.x is not None else None
    log(f'eta = {eta!r} ({res.message}); density bound 1/2 + eta/2')
    return dict(eta=eta, W=W, m=m, nv=nv)


if __name__ == '__main__':
    main(sys.argv[1])
