"""B.11 exact gauge LP (2026-12-13): cut costs with realizable triples and shared slack.

search/strip_gauge_lp.py asks every cycle of the pair product of the skeleton with itself to have
phi(V2) - phi(V1) sum <= 0 (V1: row pair u's run in its top role, in strip row (u, u+1); V2: its run in
the bottom role, in strip row (u-1, u); the two runs start at different cut columns).  That is stronger
than needed, in two ways:

1. Not every pair cycle is realizable: V1 must be the top run of a path of strip row (u, u+1) and V2 the
   bottom run of a path of strip row (u-1, u), on the same letters of u.
2. The strip edges' slack s_e = eta - chi_e + h(src) - h(dst) + phi(kk, BOT) - phi(k, TOP) >= 0 is
   available.  Over a box, sum chi = sum over strips of (eta + telescoping - s_e), and row pair u's
   mismatch sum_j phi(V2_j) - phi(V1_j) can be paid by half the slack of each strip row it lies in.

So the exact condition: on the triple product, whose vertices are pairs q = (v2, v1) of strip-product
vertices (v2 of strip row (u-1, u), v1 of strip row (u, u+1)) and whose edges are pairs of edges (e2, e1)
reading the same letter of u (BOT of e2's window = TOP of e1's window), every cycle has

    sum  phi(kk(e2), g) - phi(k(e1), g) - s(e2)/2 - s(e1)/2  <= 0,

i.e. there is psi on its vertices with phi(kk(e2), g) - phi(k(e1), g) - s(e2)/2 - s(e1)/2 + psi(q') - psi(q)
<= 0 on every edge of a strongly connected component.  Components where the two runs of u agree are
automatic (u's states agree after one equal step, so they stay equal, and the slack is >= 0).  Vertices:
those reachable from (v, start) and (start, v), v any strip vertex, by all edges; the condition is imposed
on the components of the cycle-edge subgraph.

usage: [BASE_CLASSES=...] [COUPLE=] [MAX_PAIRS=4e7] python3 search/strip_gauge_triple.py DEPTH [EXTRA_HEX+...]"""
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


def letter_csr(src, letter, n):
    """Out-edges grouped by (vertex, letter): start offsets of shape (n * 16 + 1,) and the edge order."""
    key = src.astype(np.int64) * 16 + letter
    order = np.argsort(key, kind='stable')
    start = np.searchsorted(key[order], np.arange(n * 16 + 1))
    return start, order


def main():
    t0 = time.time()
    depth = int(sys.argv[1])
    extra = [int(x, 16) for x in sys.argv[2].split('+')] if len(sys.argv) > 2 and sys.argv[2] else []
    names = [x for x in os.environ.get('COUPLE', '').split(',') if x]
    L = CE.build(depth, extra, names, t0=t0)
    PA, E = L['PA'], L['E']
    n = PA.nverts
    TOP, BOT = S._topbot()
    step = np.flatnonzero(PA.kind == 0)
    src, dst, c = PA.src[step].astype(np.int64), PA.dst[step].astype(np.int64), PA.c[step]
    gT, gB = TOP[c].astype(np.int64), BOT[c].astype(np.int64)
    oncyc = np.zeros(PA.nedges, dtype=bool)
    oncyc[E] = True
    cyc = oncyc[step]
    rowof = np.full(PA.nedges, -1, dtype=np.int64)       # LP row of a cycle edge
    rowof[E] = np.arange(len(E))
    row = rowof[step]
    # e2 runs in strip row (u-1, u): u is its bottom row pair (letter BOT); e1 in (u, u+1): u is top (TOP)
    st2, o2 = letter_csr(src, gB, n)
    st1, o1 = letter_csr(src, gT, n)
    start_v = np.flatnonzero(PA.vtype == 0)
    assert len(start_v) == 1
    s0 = int(start_v[0])
    live = np.unique(np.concatenate([src, dst]))
    front = np.unique(np.concatenate([live * n + s0, s0 * n + live]))
    seen = front.copy()
    P_src, P_dst, P_e2, P_e1 = [], [], [], []
    level = 0
    while len(front):
        level += 1
        v2, v1 = front // n, front % n
        nf = []
        for g in range(16):
            a2, b2 = st2[v2 * 16 + g], st2[v2 * 16 + g + 1]
            a1, b1 = st1[v1 * 16 + g], st1[v1 * 16 + g + 1]
            cnt = (b2 - a2) * (b1 - a1)
            ok = cnt > 0
            if not ok.any():
                continue
            fi = np.flatnonzero(ok)
            reps = cnt[fi]
            tot = int(reps.sum())
            pidx = np.repeat(fi, reps)
            off = np.arange(tot) - np.repeat(np.cumsum(reps) - reps, reps)
            w1 = (b1 - a1)[pidx]
            i2 = a2[pidx] + off // w1
            i1 = a1[pidx] + off % w1
            e2, e1 = o2[i2], o1[i1]
            nxt = dst[e2] * n + dst[e1]
            both = cyc[e2] & cyc[e1]
            if both.any():
                P_src.append(front[pidx[both]])
                P_dst.append(nxt[both])
                P_e2.append(e2[both])
                P_e1.append(e1[both])
            nf.append(nxt)
        if not nf:
            break
        nxt = np.unique(np.concatenate(nf))
        new = nxt[~np.isin(nxt, seen, assume_unique=True)]
        seen = np.union1d(seen, new)
        front = new
        if len(seen) > MAX_PAIRS:
            raise SystemExit(f'more than {MAX_PAIRS} triple vertices at level {level}; stopping')
    ps, pd = np.concatenate(P_src), np.concatenate(P_dst)
    pe2, pe1 = np.concatenate(P_e2), np.concatenate(P_e1)
    print(f'triple product: {len(seen)} vertices, {len(ps)} cycle-edge pairs, {level} levels ({time.time() - t0:.0f}s)',
          flush=True)
    V = np.unique(np.concatenate([ps, pd]))
    si, di = np.searchsorted(V, ps), np.searchsorted(V, pd)
    G = sp.csr_matrix((np.ones(len(si)), (si, di)), shape=(len(V), len(V)))
    _, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab)
    inscc = (lab[si] == lab[di]) & ((sz[lab[si]] > 1) | (si == di))
    k2 = PA.kk[step][pe2].astype(np.int64)
    k1 = PA.k[step][pe1].astype(np.int64)
    off = inscc & (k2 != k1)
    e = np.flatnonzero(off)
    print(f'gauge: {int(inscc.sum())} SCC edges, {len(e)} with the two runs of u apart, in '
          f'{len(np.unique(lab[si[e]]))} components ({time.time() - t0:.0f}s)', flush=True)
    if not len(e):
        print('no off-diagonal triple cycles: cuts cost O(1) with the plain certificate', flush=True)
        return
    if os.environ.get('CERT'):
        # (2026-12-13) post-hoc: does a given exact eta = 0 certificate (phiD, D) satisfy the condition?  On a
        # cycle of the triple product both strip walks are closed, so the h terms of the slacks cancel and the
        # cycle sums of  2 D [phi(k2) - phi(k1)] - sD(e2) - sD(e1),  sD(e) = -D chi + phiD(kk, BOT) - phiD(k, TOP),
        # decide it: an integer Bellman-Ford on the off-diagonal SCC edges reaches a fixed point iff no cycle is
        # positive (iff some psi exists).
        z = np.load(os.environ['CERT'])
        phiD, D = z['phiD'].astype(np.int64), int(z['D'])
        assert phiD.shape[0] == PA.K, (phiD.shape, PA.K)
        chi = PA.chi[step].astype(np.int64)

        def sD(ix):
            ch = np.where(chi[ix] != 127, chi[ix], 0)
            return -D * ch + phiD[PA.kk[step][ix], gB[ix]] - phiD[PA.k[step][ix], gT[ix]]
        sa, sb = sD(pe2[e]), sD(pe1[e])
        gg = gB[pe2[e]]
        w = 2 * (phiD[k2[e], gg] - phiD[k1[e], gg]) - sa - sb
        assert (sD(pe2) >= np.iinfo(np.int64).min).all()
        a_, b_ = si[e], di[e]
        hh = np.zeros(len(V), dtype=np.int64)
        for sweep in range(1, 100001):
            nh = hh.copy()
            np.maximum.at(nh, b_, hh[a_] + w)
            if np.array_equal(nh, hh):
                print(f'CERT {os.environ["CERT"]}: fixed point after {sweep} sweeps on {len(e)} triple edges: the '
                      f'certificate satisfies the exact gauge condition (max psi {int(hh.max()) / (2 * D):.4g}) '
                      f'({time.time() - t0:.0f}s)', flush=True)
                return
            hh = nh
            if sweep % 500 == 0:
                print(f'  sweep {sweep}: {int((hh[a_] + w > hh[b_]).sum())} violated ({time.time() - t0:.0f}s)', flush=True)
            if sweep == int(os.environ.get('MAX_SWEEPS', 5000)):
                print(f'CERT: no fixed point after {sweep} sweeps: a positive cycle (the certificate as found violates '
                      f'the condition; the LP may still find one that holds)', flush=True)
                return
    g = gB[pe2[e]]
    assert (g == gT[pe1[e]]).all()
    keys, o_phi = L['keys_phi'], L['o_phi']
    a2 = k2[e] * 16 + g
    a1 = k1[e] * 16 + g
    i2, i1 = np.searchsorted(keys, a2), np.searchsorted(keys, a1)
    assert (keys[i2] == a2).all() and (keys[i1] == a1).all()
    r2, r1 = row[pe2[e]], row[pe1[e]]
    assert (r2 >= 0).all() and (r1 >= 0).all()
    pv = np.unique(np.concatenate([si[e], di[e]]))
    nvar0 = L['nvar']
    pcol = lambda p: nvar0 + np.searchsorted(pv, p)  # noqa: E731
    nvar = nvar0 + len(pv)
    m = len(e)
    r = np.arange(m)
    # row: phi(k2,g) - phi(k1,g) + psi(q') - psi(q) + (A_e2 x)/2 + (A_e1 x)/2 <= (rhs_e2 + rhs_e1)/2
    A0 = L['A'].tocsr()
    H = sp.csr_matrix((np.concatenate([np.ones(m), -np.ones(m), np.ones(m), -np.ones(m)]),
                       (np.concatenate([r, r, r, r]),
                        np.concatenate([o_phi + i2, o_phi + i1, pcol(di[e]), pcol(si[e])]))), shape=(m, nvar))
    half = 0.5 * (sp.csr_matrix((np.ones(m), (r, r2)), shape=(m, A0.shape[0])) @ A0
                  + sp.csr_matrix((np.ones(m), (r, r1)), shape=(m, A0.shape[0])) @ A0)
    half = sp.hstack([half, sp.csr_matrix((m, len(pv)))]).tocsr()
    Gq = (H + half).tocsr()
    Gq.sum_duplicates()
    A = sp.vstack([sp.hstack([A0, sp.csr_matrix((A0.shape[0], len(pv)))]), Gq]).tocsr()
    rhs = np.concatenate([L['rhs'], 0.5 * (L['rhs'][r2] + L['rhs'][r1])])
    lo = np.concatenate([L['lo'], np.full(len(pv), -1e4)])
    hi = np.concatenate([L['hi'], np.full(len(pv), 1e4)])
    first = {}
    for p_, c_ in zip(pv.tolist(), lab[pv].tolist()):
        first.setdefault(c_, p_)
    pin = pcol(np.array(sorted(first.values())))
    lo[pin] = hi[pin] = 0.0
    print(f'LP: {A.shape[0]} rows ({A0.shape[0]} strip, {m} triple gauge), {nvar} columns ({time.time() - t0:.0f}s)',
          flush=True)
    cvec = np.zeros(nvar)
    cvec[0] = 1.0
    res = S._linprog(cvec, A, rhs, lo, hi, os.environ.get('METHOD', 'highspy-ipm'))
    print(f'eta = {res.x[0] if res.x is not None else None!r} with the exact gauge condition ({res.message}; '
          f'{time.time() - t0:.0f}s)', flush=True)
    if os.environ.get('DUAL') and res.x is not None:
        # (2026-12-13) decode the fake: dual mass on strip rows by window class, and on the gauge rows by
        # triple component, with the letters of u read there and the phase offset of u's two runs
        from collections import Counter
        du = np.abs(np.asarray(res.ineqlin.marginals))
        ns = A0.shape[0]
        ds, dg = du[:ns], du[ns:]
        tot = du.sum()
        print(f'dual mass: strip rows {ds.sum() / tot:.4f}, gauge rows {dg.sum() / tot:.4f}', flush=True)
        cls = S.edge_window_classes(PA, L['W'])[E]
        hasx = L['hasx']
        cnt = Counter()
        for c_, d_ in zip(cls[hasx], ds[hasx]):
            if d_ > 1e-9:
                cnt[int(c_)] += float(d_)
        t_ = sum(cnt.values())
        print('strip mass by class: ' + ', '.join(f'{k:05x}:{v / t_:.3f}' for k, v in cnt.most_common(25)), flush=True)
        comp = lab[si[e]]
        cm = Counter()
        for c_, d_ in zip(comp.tolist(), dg.tolist()):
            if d_ > 1e-9:
                cm[c_] += d_
        tg = sum(cm.values())
        for c_, d_ in cm.most_common(8):
            sel = (comp == c_) & (dg > 1e-6 * dg.max())
            lets = Counter(g[sel].tolist())
            print(f'  component {c_}: mass {d_ / tg:.3f}, {int(sel.sum())} edges with mass; letters of u: '
                  + ' '.join(f'{k:x}:{v}' for k, v in sorted(lets.items())), flush=True)


if __name__ == '__main__':
    main()
