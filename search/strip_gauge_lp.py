"""B.11 gauge LP (2026-12-13): the strip LP of a sector with the gauge condition that makes a cut cost O(1).

Why.  To glue the sector certificate to another one, every row pair is restarted at cut columns that
depend on the row (the cuts sit near windows outside the sector).  In strip row (u, u+1) the plain LP
applies from the later of the two cuts, with both runs restarted there, so row pair u is read by two
runs started at different columns: one in its top role (strip row (u, u+1)) and one in its bottom role
(strip row (u-1, u)).  The phi terms then telescope only up to

    sum_j phi(V2_j, g_j) - phi(V1_j, g_j),

and the pair (V1_j, V2_j) walks the pair product of the skeleton with itself.  After the transients of
the two strip paths (at most #SCC steps each), V1 uses only (state, letter) pairs of cycle edges in the
top role and V2 only those in the bottom role.  The difference is bounded for every word iff every cycle
of that restricted pair product has phi-sum zero, i.e. iff there is psi on its pairs with

    phi(k1, g) - phi(k2, g) = psi(p') - psi(p)     on every edge p = (k1, k2) -> p' of an SCC.

On the diagonal psi = 0 does it.  The sign: summed over strip rows, row pair u contributes + sum phi(bottom-role run) - sum phi(top-role
run), so only an upper bound on the mismatch is needed: phi(k2, g) - phi(k1, g) <= psi(p) - psi(p') with
k1 the top-role and k2 the bottom-role run (GAUGE=le, default); GAUGE=eq asks for equalities.
This script adds these rows for every
off-diagonal SCC edge of the pair product reachable from (k, start) and (start, k), k any skeleton state,
with live transitions, and solves for eta.  If eta keeps its plain value, a cut costs a constant.

usage: [BASE_CLASSES=...] [COUPLE=] python3 search/strip_gauge_lp.py DEPTH [EXTRA_HEX+...]"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.join(ROOT, 'src'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402

MAX_PAIRS = int(float(os.environ.get('MAX_PAIRS', 4e7)))


def pair_product(tab, top_ok, bot_ok, t0):
    """Pairs (k1, k2) reachable from (k, 0) and (0, k) by live transitions; returns the pair codes and the
    edges (src, dst, letter) on which both coordinates take an allowed transition (k1 top, k2 bottom)."""
    K = tab.shape[0]
    live = np.flatnonzero((tab >= 0).any(1) | (np.arange(K) == 0))
    starts = np.unique(np.concatenate([live.astype(np.int64) * K, live.astype(np.int64)]))
    idx = {int(p): i for i, p in enumerate(starts)}
    order = list(starts.tolist())
    src_l, dst_l, let_l = [], [], []
    fi = 0
    while fi < len(order):
        blk = np.array(order[fi:fi + 200000], dtype=np.int64)
        base_i = fi
        fi += len(blk)
        k1, k2 = blk // K, blk % K
        for g in range(16):
            n1, n2 = tab[k1, g], tab[k2, g]
            ok = (n1 >= 0) & (n2 >= 0)
            if not ok.any():
                continue
            nxt = n1[ok].astype(np.int64) * K + n2[ok]
            restr = top_ok[k1[ok], g] & bot_ok[k2[ok], g]
            srcs = base_i + np.flatnonzero(ok)
            for s_, p, r_ in zip(srcs.tolist(), nxt.tolist(), restr.tolist()):
                j = idx.get(p)
                if j is None:
                    j = len(order)
                    idx[p] = j
                    order.append(p)
                if r_:
                    src_l.append(s_)
                    dst_l.append(j)
                    let_l.append(g)
        if len(order) > MAX_PAIRS:
            raise SystemExit(f'more than {MAX_PAIRS} pairs; stopping')
    print(f'pair product: {len(order)} pairs, {len(src_l)} restricted edges ({time.time() - t0:.0f}s)', flush=True)
    return np.array(order, dtype=np.int64), np.array(src_l), np.array(dst_l), np.array(let_l)


def main():
    t0 = time.time()
    depth = int(sys.argv[1])
    extra = [int(x, 16) for x in sys.argv[2].split('+')] if len(sys.argv) > 2 and sys.argv[2] else []
    names = [x for x in os.environ.get('COUPLE', '').split(',') if x]
    L = CE.build(depth, extra, names, t0=t0)
    PA, E = L['PA'], L['E']
    tab = L['tab']
    K = tab.shape[0]
    TOP, BOT = S._topbot()
    top_ok = np.zeros((K, 16), dtype=bool)
    bot_ok = np.zeros((K, 16), dtype=bool)
    top_ok[PA.k[E], TOP[PA.c[E]]] = True
    bot_ok[PA.kk[E], BOT[PA.c[E]]] = True
    order, ps, pd, pg = pair_product(tab, top_ok, bot_ok, t0)
    N = len(order)
    G = sp.csr_matrix((np.ones(len(ps)), (ps, pd)), shape=(N, N))
    _, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab, minlength=N)
    inscc = (lab[ps] == lab[pd]) & ((sz[lab[ps]] > 1) | (ps == pd))
    k1, k2 = order[ps] // K, order[ps] % K
    off = inscc & (k1 != k2)
    e = np.flatnonzero(off)
    comps = np.unique(lab[ps[e]])
    print(f'gauge: {len(e)} off-diagonal SCC edges in {len(comps)} components, {len(np.unique(ps[e]))} pairs '
          f'({time.time() - t0:.0f}s)', flush=True)
    # columns: the LP's, then psi per pair that occurs
    keys = L['keys_phi']
    o_phi = L['o_phi']
    a1 = k1[e] * 16 + pg[e]
    a2 = k2[e] * 16 + pg[e]
    i1, i2 = np.searchsorted(keys, a1), np.searchsorted(keys, a2)
    assert (keys[np.minimum(i1, len(keys) - 1)] == a1).all() and (keys[np.minimum(i2, len(keys) - 1)] == a2).all(), \
        'a gauge pair reads a phi key that is not on a cycle edge'
    pv = np.unique(np.concatenate([ps[e], pd[e]]))
    nvar0 = L['nvar']
    pcol = lambda p: nvar0 + np.searchsorted(pv, p)  # noqa: E731
    nvar = nvar0 + len(pv)
    r = np.arange(len(e))
    rows = np.concatenate([r, r, r, r])
    cols = np.concatenate([o_phi + i1, o_phi + i2, pcol(pd[e]), pcol(ps[e])])
    vals = np.concatenate([np.ones(len(e)), -np.ones(len(e)), -np.ones(len(e)), np.ones(len(e))])
    Gq = sp.csr_matrix((vals, (rows, cols)), shape=(len(e), nvar))
    Gq.sum_duplicates()
    A0 = sp.hstack([L['A'], sp.csr_matrix((L['A'].shape[0], len(pv)))]).tocsr()
    A = sp.vstack([A0, Gq]).tocsr()
    # GAUGE=le (default): one-sided, phi(k2, g) - phi(k1, g) + psi(p') - psi(p) <= 0, i.e. row >= 0; the
    # mismatch enters the strip sum with a fixed sign (+ bottom-role run - top-role run), so only its
    # upper bound matters.  GAUGE=eq: equalities (two-sided; stronger than needed)
    eq = os.environ.get('GAUGE', 'le') == 'eq'
    rhs = np.concatenate([L['rhs'], np.zeros(len(e)) if eq else np.full(len(e), np.inf)])
    row_lo = np.concatenate([np.full(A0.shape[0], -np.inf), np.zeros(len(e))])
    print(f'gauge rows: {"equalities" if eq else "one-sided"}', flush=True)
    lo = np.concatenate([L['lo'], np.full(len(pv), -1e4)])
    hi = np.concatenate([L['hi'], np.full(len(pv), 1e4)])
    # psi is determined up to a constant per component: pin one pair of each
    first = {}
    for p_, c_ in zip(pv.tolist(), lab[pv].tolist()):
        first.setdefault(c_, p_)
    pin = pcol(np.array(sorted(first.values())))
    lo[pin] = hi[pin] = 0.0
    print(f'LP: {A.shape[0]} rows ({L["A"].shape[0]} strip, {len(e)} gauge equalities), {nvar} columns ({time.time() - t0:.0f}s)',
          flush=True)
    cvec = np.zeros(nvar)
    cvec[0] = 1.0
    res = S._linprog(cvec, A, rhs, lo, hi, os.environ.get('METHOD', 'highspy-ipm'), row_lo=row_lo)
    print(f'eta = {res.x[0] if res.x is not None else None!r} with the gauge condition ({res.message}; '
          f'{time.time() - t0:.0f}s)', flush=True)
    if res.x is not None:
        x = res.x
        psi = x[nvar0:]
        print(f'max |psi| = {np.abs(psi).max():.4g}, max |phi| = {np.abs(x[o_phi:o_phi + len(keys)]).max():.4g}', flush=True)


if __name__ == '__main__':
    main()
