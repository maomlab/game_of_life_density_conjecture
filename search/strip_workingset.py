"""Working-set centre rounding ([ST] alg:workingset, roadmap X.4 / S.6b, 2026-12-10).

The centre LP (eta = 0, zero objective, interior point without crossover) on a working set E' of the
cycle edges of the product, seeded by the image of a certified sub-union's tight set along the joint run
(conj:inherit: on H -> I the image covers 99.2 % of T(I)) and the self-loops.  With the letter
potentials phi' of the LP centre fixed (the carried-over values on letters no row of E' reads), the
extension test asks for vertex potentials h on all of the product with every row outside the centre's
tight set T^ strict by a margin EPS: a longest-path relaxation in integers at scale 1e9
(csrc/cycle_sep.c).  Each positive cycle it returns is added to E'; with none left, thm:workingset says
T(E_cyc) = T^, and the usual exact rounding on T^ (search/strip_g3_exact.py) plus the exact
cycle-mean check over all cycle edges finishes.

usage: [WORDS=5555,aaaa] [BASE_WORDS=...] [EPS=1e-7] [ROUNDS=30] [MAXC=100000]
       python3 search/strip_workingset.py OUT.npz BASE_CLASSES.json BASE_EXACT.npz NEW_CLASSES.json"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
import strip_g3_exact  # noqa: E402
import strip_inherit as I  # noqa: E402
from strip_cutplane import separate  # noqa: E402

t0 = time.time()
SCALE = 10 ** 9


def log(msg):
    print(f'[{time.time() - t0:7.0f}s] {msg}', flush=True)


def centre_lp(src, dst, lt, lb, chi, rows_sel, nl):
    """analytic-centre-like point of the rows rows_sel: returns (hv, hval, lv, lval, slack)"""
    s, d, a, b = src[rows_sel], dst[rows_sel], lt[rows_sel], lb[rows_sel]
    hv = np.unique(np.concatenate([s, d]))
    lv = np.unique(np.concatenate([a, b]))
    nh = len(hv)
    r = np.arange(len(s))
    A = sp.csr_matrix((np.concatenate([np.ones(len(r)), -np.ones(len(r)), np.ones(len(r)), -np.ones(len(r))]),
                       (np.concatenate([r, r, r, r]),
                        np.concatenate([np.searchsorted(hv, d), np.searchsorted(hv, s),
                                        nh + np.searchsorted(lv, a), nh + np.searchsorted(lv, b)]))),
                      shape=(len(r), nh + len(lv)))
    A.sum_duplicates()
    A.eliminate_zeros()
    rhs = -chi[rows_sel].astype(float)
    nv = A.shape[1]
    res = S._linprog(np.zeros(nv), A, rhs, np.full(nv, -1e3), np.full(nv, 1e3), 'highspy-ipm')
    if res.status != 0:
        return None
    x = np.asarray(res.x)
    return hv, x[:nh], lv, x[nh:], rhs - A @ x


def main():
    out, bc, bx, nc = sys.argv[1:5]
    eps = float(os.environ.get('EPS', '1e-7'))
    rounds = int(os.environ.get('ROUNDS', '30'))
    maxc = int(os.environ.get('MAXC', '100000'))
    Wb, Tb, PAb = I.build([int(r) for r in json.load(open(bc))], os.environ.get('BASE_WORDS', ''))
    log(f'base: {len(Wb)} windows, K {PAb.K}, {PAb.nedges} edges')
    new_classes = [int(r) for r in json.load(open(nc))]
    json.dump(new_classes, open(out.replace('.npz', '_classes.json'), 'w'))
    Wn, Tn, PAn = I.build(new_classes, os.environ.get('WORDS', ''))
    K = PAn.K
    log(f'new: {len(Wn)} windows, K {K}, {PAn.nedges} edges')
    zb = np.load(bx)
    phiD, D = zb['phiD'], int(zb['D'])
    part = I.partners(Tn, Tb)
    phi1 = np.zeros((K, 16))
    for a, p in enumerate(part):
        if p:
            phi1[a] = phiD[p[0]] / D
    img, mapped = I.image(PAb, zb['T'], PAn, part)
    log(f'image of T(base): {int(img.sum())} edges; {int(mapped.sum())} of {PAn.nedges} edges have a base counterpart')
    del PAb
    # cycle edges (step edges inside nontrivial strongly connected components, and self-loops)
    n = PAn.nverts
    st = np.flatnonzero(PAn.kind == 0)
    s0, d0 = PAn.src[st], PAn.dst[st]
    _, lab = connected_components(sp.csr_matrix((np.ones(len(st)), (s0, d0)), shape=(n, n)), directed=True, connection='strong')
    sz = np.bincount(lab)
    st = st[(lab[s0] == lab[d0]) & ((sz[lab[s0]] > 1) | (s0 == d0))]
    TOP, BOT = S._topbot()
    src, dst, cc = PAn.src[st].astype(np.int64), PAn.dst[st].astype(np.int64), PAn.c[st]
    chi = np.where(PAn.chi[st] != 127, PAn.chi[st].astype(np.int64), 0)
    lt = PAn.k[st].astype(np.int64) * 16 + TOP[cc]
    lb = PAn.kk[st].astype(np.int64) * 16 + BOT[cc]
    m = len(st)
    inE = img[st] | (src == dst)
    log(f'cycle edges {m}; seed: {int(img[st].sum())} image edges, {int((src == dst).sum())} self-loops -> |E\'| {int(inE.sum())}')
    hS = np.zeros(n, dtype=np.int64)
    for rnd in range(rounds):
        sel = np.flatnonzero(inE)
        t1 = time.time()
        res = centre_lp(src, dst, lt, lb, chi, sel, K * 16)
        if res is None:
            log(f'round {rnd}: centre LP on {len(sel)} rows failed: no eta = 0 point even on the working set (a fake)')
            return
        hv, hval, lv, lval, slack = res
        phic = phi1.ravel().copy()
        phic[lv] = lval
        tight = np.zeros(m, dtype=bool)
        tight[sel[slack < 1e-9]] = True
        log(f'round {rnd}: centre LP on |E\'| = {len(sel)} rows, {len(hv)} h, {len(lv)} letters ({time.time() - t1:.0f}s); '
            f'|T^| {int(tight.sum())}; slack counts < 1e-12, 1e-9, 1e-7: '
            f'{[int((slack < t).sum()) for t in (1e-12, 1e-9, 1e-7)]}')
        # extension test: h[dst] - h[src] <= c_e - margin_e, in integers g = -h * SCALE (longest path)
        c = -chi + phic[lb] - phic[lt]
        margin = np.full(m, eps)
        margin[sel] = np.minimum(eps, np.maximum(slack, 0) / 2)
        Wt = np.rint(-c * SCALE).astype(np.int64) + np.rint(margin * SCALE).astype(np.int64)
        Wt[tight] -= 1                                 # 1e-9 of play on the centre's tight rows
        h0 = np.full(n, -(1 << 50), dtype=np.int64)
        h0[hv] = np.rint(-hval * SCALE).astype(np.int64)
        inV = np.zeros(n, dtype=bool)
        inV[hv] = True
        h0[~inV & (hS != 0)] = hS[~inV & (hS != 0)]
        t1 = time.time()
        cycles, g, msg = separate(out.replace('.npz', ''), n, src.astype(np.int32), dst.astype(np.int32), Wt, h0, maxc)
        hS = g
        add = np.unique(np.concatenate(cycles)) if cycles else np.zeros(0, dtype=np.int64)
        newe = int((~inE[add]).sum())
        log(f'  extension test: {msg} ({time.time() - t1:.0f}s); {len(cycles)} violating cycles, {newe} new edges')
        if not cycles:
            break
        if newe == 0:
            log('  every violating cycle lies in E\' already (tolerance): stop')
            return
        inE[add] = True
    else:
        log('round limit')
        return
    # exact rounding on T^ with the full product (format of search/strip_g3_resolve.py)
    h = np.zeros(n)
    on = hS > -(1 << 49)
    h[on] = -hS[on] / SCALE
    dual = np.zeros(PAn.nedges)
    dual[st[tight]] = 1.0
    np.savez_compressed(out, phi=phic.reshape(K, 16), psi=np.zeros(K), h=h, dual=dual, eta=0.0, C=0.0,
                        src=PAn.src, dst=PAn.dst, kind=PAn.kind, k=PAn.k, kk=PAn.kk, c=PAn.c, chi=PAn.chi, nverts=n,
                        workset=st[inE])
    log(f'working set final: {int(inE.sum())} of {m} cycle edges ({100 * inE.mean():.1f} %); exact rounding on |T^| {int(tight.sum())}')
    strip_g3_exact.main(out, 'exact', 0.5, 25)
    log('done')


if __name__ == '__main__':
    main()
