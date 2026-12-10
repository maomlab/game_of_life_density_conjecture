"""Exact eta = 0 by rounding onto the tight subspace (compute roadmap G.3, prop:round; 2026-12-05).

Input: the npz of search/strip_g3_resolve.py (phi, h, duals, product arrays).  Steps:
  1. T^ = interior edges with dual mass above a threshold (the support of the optimal fakes), checked
     against near-zero reduced cost under (phi, h).
  2. The T^ equations  h(t) - h(s) + phi(k, top c) - phi(kk, bot c) = -chi  (LP convention, eta = 0),
     in the unknowns h (T^ vertices) and phi (letters used by T^).
  3. Sparse elimination modulo a prime p: rank, pivots and fill, pivoting on h first (incidence
     structure) and on entries +-1.
  4. With the pivot order fixed: exact elimination over Q (Fractions), free variables set to their
     LP values rounded to 1/Q, back-substitution; every phi outside T^ keeps its rounded value.
  5. The exact slack of the resulting phi (strips.exact_slack, Howard + integer Bellman-Ford) must
     be <= 0: an exact certificate with eta = 0.
usage: python3 search/strip_g3_exact.py IN.npz [mod|exact] [THRESH] [LOG2Q] [ETA (a fraction, default 0)]
THRESH > 0: T^ = edges with dual > THRESH; THRESH < 0: T^ = edges with reduced cost < |THRESH| lying on
cycles of that subgraph (use when the dual support misses tight edges)."""
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

P_MOD = 2147483629          # a prime below 2^31


def load(path):
    z = np.load(path)
    return {k: z[k] for k in z.files}


def tight_edges(z, thresh, by_reduced=False):
    TOP, BOT = S._topbot()
    st = (z['kind'] == 0) & (z['chi'] != 127)
    dual = z['dual']
    T = st & (dual > thresh)
    # reduced cost under (phi, h) in the LP convention: -chi - [h(t) - h(s) + phi(k,top) - phi(kk,bot) - eta] >= 0
    phi, h = z['phi'], z['h']
    s, t, k, kk, c, chi = z['src'], z['dst'], z['k'], z['kk'], z['c'], z['chi'].astype(float)
    red = -chi - (h[t] - h[s] + phi[k, TOP[c]] - phi[kk, BOT[c]] - float(z['eta']))
    if by_reduced:                           # near-tight edges that lie on cycles of the near-tight graph
        import scipy.sparse as sp
        from scipy.sparse.csgraph import connected_components
        sel = st & (red < thresh)
        n = int(z['nverts'])
        G = sp.csr_matrix((np.ones(int(sel.sum())), (s[sel], t[sel])), shape=(n, n))
        nc, lab = connected_components(G, directed=True, connection='strong')
        sz = np.bincount(lab, minlength=nc)
        T = sel & (lab[s] == lab[t]) & (sz[lab[s]] > 1)
    return T, red, st


def build_system(z, T, eta_t=Fraction(0)):
    TOP, BOT = S._topbot()
    idx = np.flatnonzero(T)
    rows = []
    for e in idx:
        s, t = int(z['src'][e]), int(z['dst'][e])
        a = int(z['k'][e]) * 16 + int(TOP[z['c'][e]])
        b = int(z['kk'][e]) * 16 + int(BOT[z['c'][e]])
        r = defaultdict(int)
        r[('h', t)] += 1
        r[('h', s)] -= 1
        r[('p', a)] += 1
        r[('p', b)] -= 1
        r = {key: v for key, v in r.items() if v}
        rows.append((r, eta_t - int(z['chi'][e])))
    return rows


def eliminate_mod(rows, p=P_MOD):
    rows = [(r, 0) for r, _ in rows]          # the rank does not depend on the right-hand side
    """Row-echelon form mod p with pivots chosen greedily (h before phi, sparse columns first).
    Returns (rank, pivot list [(row index, pivot var)], fill statistics)."""
    t0 = time.time()
    colrows = defaultdict(set)
    R = []
    for i, (r, rhs) in enumerate(rows):
        R.append({k: v % p for k, v in r.items()})
        for k in r:
            colrows[k].add(i)
    pivots, done = [], set()
    order = sorted(range(len(R)), key=lambda i: len(R[i]))
    maxlen = 0
    for i in order:
        r = R[i]
        if not r:
            continue
        # pick pivot: prefer h variables, then the variable occurring in fewest live rows
        cand = sorted(r, key=lambda key: (key[0] != 'h', len(colrows[key])))
        pv = cand[0]
        inv = pow(r[pv], p - 2, p)
        for j in list(colrows[pv]):
            if j == i or j in done:
                continue
            rj = R[j]
            f = rj.get(pv)
            if not f:
                continue
            f = f * inv % p
            for key, v in r.items():
                nv = (rj.get(key, 0) - f * v) % p
                if nv:
                    if key not in rj:
                        colrows[key].add(j)
                    rj[key] = nv
                else:
                    if key in rj:
                        del rj[key]
                        colrows[key].discard(j)
            maxlen = max(maxlen, len(rj))
        done.add(i)
        pivots.append((i, pv))
        for key in r:
            colrows[key].discard(i)
        if len(pivots) % 5000 == 0:
            print(f'  mod-p elimination: {len(pivots)} pivots, max row {maxlen} ({time.time() - t0:.0f}s)', flush=True)
    return len(pivots), pivots, maxlen


def main(path, mode='mod', thresh=1e-7, log2q=20, eta_t=Fraction(0)):
    t0 = time.time()
    z = load(path)
    by_red = thresh < 0                       # negative threshold: T^ by reduced cost < |thresh|
    thresh = abs(thresh)
    T, red, st = tight_edges(z, thresh, by_red)
    print(f'{int(st.sum())} interior edges; dual > {thresh:g}: {int(T.sum())}; '
          f'reduced cost on them: max {red[T].max():.2e}; edges with reduced cost < 1e-6: {int((st & (red < 1e-6)).sum())}',
          flush=True)
    TOP, BOT = S._topbot()
    # (2026-12-10) the maximum cycle mean reads cycles only: pass the step edges inside nontrivial strongly
    # connected components (and self-loops); start and terminal edges lie on no cycle
    import scipy.sparse as sp
    from scipy.sparse.csgraph import connected_components
    nv_ = int(z['nverts'])
    st_all = np.flatnonzero(z['kind'] == 0)
    s0, d0 = z['src'][st_all], z['dst'][st_all]
    _, lab0 = connected_components(sp.csr_matrix((np.ones(len(st_all)), (s0, d0)), shape=(nv_, nv_)),
                                   directed=True, connection='strong')
    sz0 = np.bincount(lab0)
    stidx = st_all[(lab0[s0] == lab0[d0]) & ((sz0[lab0[s0]] > 1) | (s0 == d0))]   # in exact_slack's order
    print(f'exact check on {len(stidx)} of {len(st_all)} step edges (those on cycles)', flush=True)
    PA = S.ProductArrays(nv_, z['src'][stidx], z['dst'][stidx], z['kind'][stidx], z['k'][stidx], z['kk'][stidx],
                         z['c'][stidx], z['chi'][stidx], None, None, None, None, None, z['phi'].shape[0])
    for rnd in range(12):
        res = solve_once(z, T, eta_t, mode, log2q, t0)
        if res is None:
            return
        phiD, D = res
        # (2026-12-11) warm start from the floating LP potentials (longest-path sign): when eta = 0
        # holds, the integer relaxation only repairs the rounding (E1: Howard ran for hours)
        h0 = None
        if 'h' in z and eta_t == 0 and not os.environ.get('NO_WARM'):
            h0 = -np.floor(np.asarray(z['h'], dtype=float) * D).astype(np.int64)
        ev, ok, ex = S.exact_slack(PA, phiD.astype(float) / D, D, potentials=True, h0=h0)
        print(f'round {rnd}: |T^| = {int(T.sum())}; EXACT slack {ev} = {float(ev):.3e} (target {eta_t}; '
              f'certified {ok}) ({time.time() - t0:.0f}s)', flush=True)
        if ev is not None and ev <= eta_t and ok:
            np.savez_compressed(path.replace('.npz', '_exact.npz'), phiD=phiD, D=D, T=np.flatnonzero(T))
            print(f'EXACT certificate with eta = {eta_t} found and saved', flush=True)
            return
        # edges on the binding cycle(s): tight at the final potentials and on cycles of the tight graph
        import scipy.sparse as sp
        from scipy.sparse.csgraph import connected_components
        tight = ex['tight']
        s_, t_ = ex['edges'][0], ex['edges'][1]
        n = int(z['nverts'])
        G = sp.csr_matrix((np.ones(int(tight.sum())), (s_[tight], t_[tight])), shape=(n, n))
        nc, lab = connected_components(G, directed=True, connection='strong')
        sz = np.bincount(lab, minlength=nc)
        oncyc = tight & (lab[s_] == lab[t_]) & (sz[lab[s_]] > 1)
        add = stidx[oncyc]
        new = int((~T[add]).sum())
        print(f'  binding cycles: {int(oncyc.sum())} edges, {new} not in T^; adding them', flush=True)
        if new == 0:
            print('  no new edges: the failure is not a missing tight edge (rounding error); stop', flush=True)
            return
        T = T.copy()
        T[add] = True


def solve_once(z, T, eta_t, mode, log2q, t0):
    rows = build_system(z, T, eta_t)
    nh = len({k for r, _ in rows for k in r if k[0] == 'h'})
    nphi = len({k for r, _ in rows for k in r if k[0] == 'p'})
    print(f'system: {len(rows)} equations, {nh} h unknowns, {nphi} phi unknowns ({time.time() - t0:.0f}s)', flush=True)
    rank, pivots, maxlen = eliminate_mod(rows)
    nphi_piv = sum(1 for _, pv in pivots if pv[0] == 'p')
    print(f'rank {rank} (h pivots {rank - nphi_piv}, phi pivots {nphi_piv}); max row length {maxlen} '
          f'({time.time() - t0:.0f}s)', flush=True)
    if mode != 'exact':
        return None
    Q = 1 << log2q
    R = [({k: Fraction(v) for k, v in r.items()}, Fraction(rhs)) for r, rhs in rows]
    piv_of = {}
    for i, pv in pivots:
        r, rhs = R[i]
        changed = True
        while changed:
            changed = False
            for key in list(r):
                if key in r and key in piv_of and key != pv:
                    j = piv_of[key]
                    rj, rhsj = R[j]
                    f = r[key] / rj[key]
                    for k2, v2 in rj.items():
                        nv = r.get(k2, 0) - f * v2
                        if nv:
                            r[k2] = nv
                        elif k2 in r:
                            del r[k2]
                    rhs -= f * rhsj
                    changed = True
        if pv not in r:
            continue
        R[i] = (r, rhs)
        piv_of[pv] = i
    phi, h = z['phi'], z['h']
    val = {}

    def lpval(key):
        return Fraction(round(float(h[key[1]] if key[0] == 'h' else phi.ravel()[key[1]]) * Q), Q)
    for i, pv in reversed(pivots):
        if pv not in piv_of:
            continue
        r, rhs = R[piv_of[pv]]
        acc = rhs
        for key, v in r.items():
            if key == pv:
                continue
            if key not in val:
                val[key] = lpval(key)
            acc -= v * val[key]
        val[pv] = acc / r[pv]
    dens = {v.denominator for k, v in val.items() if k[0] == 'p'}
    D = Q
    for dd in dens:
        D = D * dd // int(np.gcd(D, dd))
    chg = max((abs(float(v) - float(phi.ravel()[k[1]])) for k, v in val.items() if k[0] == 'p'), default=0.0)
    print(f'exact solve done: common denominator 2^{np.log2(float(D)):.1f}; max |change| on T^ letters {chg:.2e} '
          f'({time.time() - t0:.0f}s)', flush=True)
    if D > (1 << 40):
        print('denominator too large for the integer check', flush=True)
        return None
    phiD = np.rint(np.round(phi * Q) * (D // Q)).astype(np.int64)
    for key, v in val.items():
        if key[0] == 'p':
            phiD.ravel()[key[1]] = int(v * D)
    return phiD, D


if __name__ == '__main__':
    a = sys.argv[1:]
    main(a[0], *(a[1:2]), *(float(x) for x in a[2:3]), *(int(x) for x in a[3:4]),
         *(Fraction(x) for x in a[4:5]))
