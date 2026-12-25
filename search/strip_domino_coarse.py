"""Domino coupling: the pattern frequencies of 3 x 4 blocks read along a strip and of 4 x 3 blocks read across two
strips agree after a quarter turn ([CA] Y.2, [SG] U.1-U.2, lem:isotropy; 2026-12-24).

The coupled strip LP averages a certificate over the eight signed permutations, so that the frequency of a 3 x 3 pair
window equals that of its rotations.  Here the same is asked of two adjacent windows.  A horizontal domino is four
consecutive columns (a, b, c, d) of one strip.  A vertical domino is a window T above a window B that share a row pair on
three columns; no strip reads it, but the row pair in the middle has one skeleton state s, which the strip of T sees
as its bottom run and the strip of B as its top run.  Unknowns:

    u(a, v)       previous letter and product vertex (what comes after an edge e depends only on e's first letter and target,
                  so the pairs of consecutive edges merge into steps (a, v) -> e2; the optimum is that of a potential per edge),
    alpha(T, s)   window and bottom state,   beta(B, s)   window and top state,   gamma(D)   horizontal domino;

    step (a, v), e2 with domino D:  chi(e2) + alpha(e2) + beta(e2) + gamma(D) + u(target of the step) - u(a, v) <= eta
    vertical domino (T, B, s):      -gamma'(D') - alpha(T, s) - beta(B, s) <= 0,   D' the transpose of T over B,

gamma'(D') = mean of gamma over the orbit of D' under the two flips and the exchange of generations, plus delta(D')
minus the mean of delta over the orbit (so horizontal and vertical counts are each invariant, and agree).

Sum over all strips of a configuration and of its eight images: horizontal and vertical domino counts of the family agree
under the transpose, the counts of a horizontal domino and its flips agree, alpha and beta cancel against the second line at every site, and u telescopes, so the density
is at most 1/2 + eta/2.  phi(k, g) is contained in (alpha, beta), and the window coupling in gamma.

SYM=1: solve on points invariant under the exchange of generations and the top-bottom flip (which exchanges T and B, alpha
and beta): one row and one column per orbit, the same optimum (about 4x smaller).

usage: BASE_CLASSES=W.json SKEL_CLASSES=C.json [CASCADE=1 FORBID=w RECENCY=..] [KEY=domino|window] [METHOD=..] [SIZE=1]
       python3 search/strip_domino.py DEPTH
SAVE_X=x.npy, X0=x.npy: save the point, or read it instead of solving; EXACT=1|out.npz [LOG2Q=23]: round it to an exact bound.
MARGIN=eta0 MARGIN_T=T.json: instead of eta, the largest bonus per window outside T that eta0 can pay for.
KEY=window: gamma depends on the first window only (a control: the value of the ordinary coupled LP)."""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
import strip_coupled_eta as CE  # noqa: E402

BIT = np.array([[[(d >> (r + 3 * t)) & 1 for t in (0, 1)] for r in range(3)] for d in range(64)], dtype=np.int64)


def pat3(tab, a, b, c):
    return (tab[a].astype(np.int64) << 8) | (tab[b].astype(np.int64) << 4) | tab[c].astype(np.int64)


def transpose_code(Ta, Tb, Tc, Bc_):
    """The horizontal domino whose columns are the four rows of T = (a, b, c) over B (Bc_: B's three letters)."""
    out = np.zeros(len(Ta), dtype=np.int64)
    for r in range(4):
        L = np.zeros(len(Ta), dtype=np.int64)
        for j in range(3):
            for t in (0, 1):
                x = BIT[(Ta, Tb, Tc)[j], r, t] if r < 3 else BIT[Bc_[j], 2, t]
                L |= x << (j + 3 * t)
        out |= L << (6 * (3 - r))
    return out


def orbit(D, window=False):
    """The 8 images (axis 0) of horizontal dominoes (4 letters) or windows (3 letters) under the flips and the swap."""
    import strip_sym as SY
    n = 3 if window else 4
    cs = np.array([SY.swap_col(d) for d in range(64)], dtype=np.int64)
    cf = np.array([SY.flip_col(d) for d in range(64)], dtype=np.int64)
    let = [(D >> (6 * (n - 1 - i))) & 63 for i in range(n)]
    pack = lambda q: sum(x << (6 * (n - 1 - i)) for i, x in enumerate(q))   # noqa: E731
    out = []
    for h in (0, 1):
        for v in (0, 1):
            for sw in (0, 1):
                q = let[::-1] if h else let
                q = [cf[x] for x in q] if v else q
                q = [cs[x] for x in q] if sw else q
                out.append(pack(q))
    return np.stack(out)


def join(ka, kb):
    """All index pairs (i, j) with ka[i] == kb[j]."""
    oa, ob = np.argsort(ka, kind='stable'), np.argsort(kb, kind='stable')
    sa, sb = ka[oa], kb[ob]
    lo, hi = np.searchsorted(sb, sa, 'left'), np.searchsorted(sb, sa, 'right')
    n = hi - lo
    i = np.repeat(np.arange(len(sa)), n)
    off = np.arange(n.sum()) - np.repeat(np.cumsum(n) - n, n)
    return oa[i], ob[np.repeat(lo, n) + off]


def orb_all(D, has):
    """Which dominoes have all eight images in the table ``has``."""
    ok = np.zeros(1 << 24, bool)
    u = np.zeros(1 << 24, bool)
    u[D] = True
    u = np.flatnonzero(u)
    ok[u] = has[orbit(u)].all(axis=0)
    return ok[D]


def cyc(s, d, n):
    _, lab = connected_components(sp.csr_matrix((np.ones(len(s), np.int8), (s, d)), shape=(n, n)), directed=True,
                                  connection='strong')
    sz = np.bincount(lab)
    return (lab[s] == lab[d]) & ((sz[lab[s]] > 1) | (s == d))


def images(nodes, s, c, q, B, lift, ts, tv):
    """Where the two symmetries send each live edge (positions in ``nodes``); edges are (source, letter, counters)."""
    import strip_sym as SY
    cs = np.array([SY.swap_col(d) for d in range(64)], dtype=np.int64)
    cf = np.array([SY.flip_col(d) for d in range(64)], dtype=np.int64)
    key = (s[nodes] * 64 + c[nodes]) * (B * B) + q[nodes]
    o = np.argsort(key)
    sk = key[o]

    def f(vm, cm, qi):
        img = (vm[s[nodes]].astype(np.int64) * 64 + cm[c[nodes]]) * (B * B) + qi
        p = np.minimum(np.searchsorted(sk, img), len(sk) - 1)
        assert (sk[p] == img).all(), 'the filtered graph is not symmetric'
        return o[p]
    qn = q[nodes]
    ls, lv = (lift['cs'], lift['cv']) if lift else (np.zeros(1, np.int64), np.zeros(1, np.int64))
    return f(ts, cs, ls[qn // B] * B + ls[qn % B]), f(tv, cf, lv[qn % B] * B + lv[qn // B])


def relax(n, s, t, w, h0, lim):
    """Integer potentials H with H(t) >= H(s) + w on every step, found from h0, or None (positive cycle or time limit)."""
    import subprocess
    import tempfile
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as td:
        fin, fout, fh0 = (os.path.join(td, f) for f in ('g.bin', 'h.bin', 'h0.bin'))
        with open(fin, 'wb') as fh:
            np.array([n, len(s)], dtype=np.int64).tofile(fh)
            for v, ty in ((s, np.int32), (t, np.int32), (w, np.int64)):
                np.asarray(v, dtype=ty).tofile(fh)
        np.asarray(h0, dtype=np.int64).tofile(fh0)
        try:
            r = subprocess.run([S._cycle_mean_binary(), fin, fout, fh0, 'feas'], capture_output=True, text=True, timeout=lim)
        except subprocess.TimeoutExpired:
            return None
        if 'uncertified' in r.stdout or 'certified' not in r.stdout:
            return None
        return np.fromfile(fout, dtype=np.int64, count=n)


def exact_bound(full, gam, bet, dlt, uu, eta_lp, gk, na, chi, ne, nodes, ia, ib, t0):
    """An exact upper bound for eta from a point of the LP.  Units 1 / (8 D): gamma, delta multiples of 1/D, so that
    the orbit means are integers; beta rounded; alpha(T, s) = the least value its vertical rows allow (so they hold
    exactly); u from the LP, improved by integer relaxation, and checked on every step.  The bound holds for the filtered graph, i.e. for what occurs with positive frequency."""
    from fractions import Fraction
    x1, x2, gh, gv, i, j, ov = full
    D = 1 << int(os.environ.get('LOG2Q', '23'))
    G, Dl, B = (np.rint(v * q).astype(np.int64) for v, q in ((gam, D), (dlt, D), (bet, 8 * D)))
    req = -8 * Dl[np.searchsorted(gk, gv)]
    for o in ov:
        q = np.searchsorted(gk, o)
        req -= G[q] - Dl[q]
    A = np.full(na, np.iinfo(np.int64).min)
    np.maximum.at(A, i, req - B[j])
    assert (A[ia] > np.iinfo(np.int64).min).all(), 'a live edge without a vertical domino'
    assert (A[i] + B[j] >= req).all()
    w = 8 * D * np.rint(chi[x2]).astype(np.int64) + A[ia] + B[ib] + 8 * G[np.searchsorted(gk, gh)]
    s_, t_ = np.searchsorted(nodes, x1), np.searchsorted(nodes, ne[x2])
    # first the bound that the LP's own u gives (no search at all), then smaller targets, each proved by integer longest-path
    # relaxation from u (csrc/cycle_mean with a warm start; it stops at a positive cycle)
    U = np.rint(uu * (8 * D)).astype(np.int64)
    best = int((w + U[t_] - U[s_]).max())
    print(f'EXACT domino bound from the potentials alone: eta <= {best / (8 * D):.9f} ({time.time() - t0:.0f}s)', flush=True)
    lim = float(os.environ.get('EXACT_TIME', '1200'))
    for gap in (1e-7, 4e-7, 1.6e-6, 6.4e-6, 2.56e-5):
        tgt = int(np.ceil((eta_lp + gap) * 8 * D))
        if tgt >= best:
            break
        H = relax(len(nodes), s_, t_, w - tgt, -U, lim)
        print(f'  target {tgt / (8 * D):.9f}: {"proved" if H is not None else "not proved"} ({time.time() - t0:.0f}s)', flush=True)
        if H is not None:
            best, U = tgt, -H
            break
    assert (w + U[t_] - U[s_] <= best).all()             # the certificate, checked edge by edge
    eta, cert = Fraction(best, 8 * D), True
    print(f'EXACT domino bound: eta <= {eta} = {float(eta):.9f}, density <= {0.5 + float(eta) / 2:.9f}; certified {cert} on '
          f'{len(w)} steps ({time.time() - t0:.0f}s)', flush=True)
    if os.environ['EXACT'].endswith('.npz'):
        np.savez_compressed(os.environ['EXACT'], gamma=G, delta=Dl, beta=B, alpha=A, gk=gk, D=D, eta=str(eta), u=U)


def win_img(w, v):
    import strip_sym as SY
    m = np.array([(SY.flip_col if v else SY.swap_col)(d) for d in range(64)], dtype=np.int64)
    out, n = np.zeros_like(w), 0
    while n < 24:                                        # 3 or 4 letters; higher ones are 0 and stay 0
        out |= m[(w >> n) & 63] << n
        n += 6
    return out


def coarse_lp(jc, x1, x2, gh, gv, i, j, ov, gk, ka, kb, win, k, kk, chi, ne, nodes, tab, a, b, c, TOP, BOT, t0):
    """A test: alpha(T, s) = phi(s, letters) + a(T, c(s)), beta(B, s) = -phi(s, letters) + b(B, c(s)), with c(s) the state of the
    cascade of depth jc (jc = 0: no state).  No symmetry folding."""
    import json
    from gol_density import pairwin
    from strip_cascade_skel import cascade_skeleton
    tab = np.asarray(tab)
    cs = np.zeros(len(tab), np.int64)
    if jc:
        adm = np.flatnonzero(pairwin.admissible_table())
        rd = lambda q: np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(os.environ[q]))]), adm)   # noqa: E731
        tc = S.skeleton_table(cascade_skeleton(rd('SKEL_CLASSES'), rd('BASE_CLASSES'), jc, recency=None))
        cs[:] = -1
        cs[0] = 0
        st = [0]
        while st:
            q = st.pop()
            for g in range(16):
                n = int(tab[q, g])
                if n >= 0 and cs[n] < 0:
                    cs[n] = tc[cs[q], g]
                    assert cs[n] >= 0
                    st.append(n)
    m1 = len(x1)
    pt = pat3(TOP, a, b, c)
    pb = pat3(BOT, a, b, c)
    f1, f2 = (pb[x2] << 24) | kk[x2], (pt[x2] << 24) | k[x2]
    kf = np.unique(np.concatenate([f1, f2]))
    a1, b1 = (win[x2] << 24) | cs[kk[x2]], (win[x2] << 24) | cs[k[x2]]
    cc = lambda q: (q >> 24 << 24) | cs[q & 0xFFFFFF]   # noqa: E731
    va, vb = cc(ka[i]), cc(kb[j])
    qa, qb = np.unique(np.concatenate([a1, va])), np.unique(np.concatenate([b1, vb]))
    ia, ib = np.searchsorted(qa, va), np.searchsorted(qb, vb)
    _, keep = np.unique(ia * len(qb) + ib, return_index=True)
    ia, ib, gv, ov = ia[keep], ib[keep], gv[keep], ov[:, keep]
    m2, nu, ng = len(ia), len(nodes), len(gk)
    og, od = 1 + nu, 1 + nu + ng
    of = od + ng
    oa = of + len(kf)
    ob = oa + len(qa)
    nc = ob + len(qb)
    r1, r2 = np.arange(m1), m1 + np.arange(m2)
    P = lambda u, q: np.searchsorted(u, q)   # noqa: E731
    rows = [r1] * 8 + [r2] * 19
    cols = [np.zeros(m1, np.int64), 1 + P(nodes, ne[x2]), 1 + P(nodes, x1), og + P(gk, gh), of + P(kf, f1), of + P(kf, f2), oa + P(qa, a1),
            ob + P(qb, b1)] + [og + P(gk, o) for o in ov] + [oa + ia, ob + ib, od + P(gk, gv)] + [od + P(gk, o) for o in ov]
    vals = [np.full(m1, q) for q in (-1., 1., -1., 1., 1., -1., 1., 1.)] + [np.full(m2, -.125)] * 8 + [np.full(m2, -1.)] * 3 + [np.full(m2, .125)] * 8
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m1 + m2, nc))
    print(f'COARSE {jc}: {m1} strip rows, {m2} vertical rows, {nc} columns: phi {len(kf)}, a {len(qa)}, b {len(qb)} ({time.time() - t0:.0f}s)',
          flush=True)
    rhs = np.concatenate([-chi[x2].astype(float), np.zeros(m2)])
    lo, hi, cv = np.full(nc, -1e2), np.full(nc, 1e2), np.zeros(nc)
    lo[0], hi[0], cv[0] = -1, 1, 1
    lo[1] = hi[1] = 0
    res = S._linprog(cv, A, rhs, lo, hi, os.environ.get('METHOD', 'highspy-ipm'))
    print(f'eta = {float(res.x[0])!r} (coarse {jc}, {time.time() - t0:.0f}s)', flush=True)


def main():
    t0 = time.time()
    os.environ.setdefault('PARTNER', '1')                # strip_coupled_eta.partner_filter: implied by the filter below, cheaper
    L = CE.build(int(sys.argv[1]), [], ['rot', 'flip'], t0=t0, arrays_only=True)
    PA, E, WIN = L['PA'], L['E'], L['W']
    TOP, BOT = S._topbot()
    s, d = PA.src[E].astype(np.int64), PA.dst[E].astype(np.int64)
    a, b, c = PA.va[s].astype(np.int64), PA.vb[s].astype(np.int64), PA.c[E].astype(np.int64)
    lift = getattr(PA, 'lifted', None)
    qB = lift['B'] if lift else 1
    qc = lift['q'][E].astype(np.int64) if lift else np.zeros(len(E), np.int8)
    k, kk, chi = PA.k[E].astype(np.int64), PA.kk[E].astype(np.int64), PA.chi[E].astype(np.int8)
    assert (PA.chi[E] != 127).all()
    tab = L['tab']
    del L, PA.src, PA.dst, PA.k, PA.kk, PA.c, PA.chi, PA.kind
    win = (a << 12) | (b << 6) | c
    ptop, pbot = pat3(TOP, a, b, c).astype(np.int16), pat3(BOT, a, b, c).astype(np.int16)
    a, b, c = (v.astype(np.uint8) for v in (a, b, c))    # 5e8 edges on all windows at depth 3: keep the arrays small
    d += a.astype(np.int64) * PA.nverts
    nk, ne = np.unique(d, return_inverse=True)   # nodes (first letter, target); ne: the node an edge leads to
    del d
    ne = ne.astype(np.int32)
    na_, nv_ = nk // PA.nverts, nk % PA.nverts
    e1, e2 = join(nv_, s)                                # steps: a node and an edge that leaves its vertex
    print(f'{len(E)} edges, {len(nk)} nodes, {len(e1)} steps ({time.time() - t0:.0f}s)', flush=True)
    dh = (na_[e1] << 18) | win[e2]
    live = np.ones(len(E), dtype=bool)                   # edges still in the graph
    arc = np.ones(len(e1), dtype=bool)
    rnd = 0
    while True:
        rnd += 1
        # vertical dominoes between live edges: alpha keys (window, bottom state), beta keys (window, top state)
        ka, ia = np.unique((win[live] << 24) | kk[live], return_index=True)
        kb, ib = np.unique((win[live] << 24) | k[live], return_index=True)
        ea, eb = np.flatnonzero(live)[ia], np.flatnonzero(live)[ib]
        i, j = join((pbot[ea].astype(np.int64) << 24) | kk[ea], (ptop[eb].astype(np.int64) << 24) | k[eb])
        T, B = ea[i], eb[j]
        dv = transpose_code(a[T], b[T], c[T], (a[B], b[B], c[B]))
        has = np.zeros(1 << 24, bool)                    # dominoes read by a live step
        has[dh[arc]] = True
        okv = orb_all(dv, has)
        i, j, dv = i[okv], j[okv], dv[okv]
        has[:] = False                                   # dominoes with a vertical copy, closed under the flips and the swap
        has[dv] = True
        u_ = np.flatnonzero(has)
        has[orbit(u_).ravel()] = True
        arc2 = arc & has[dh]
        sa, sb = np.zeros(len(ka), bool), np.zeros(len(kb), bool)
        sa[i] = True
        sb[j] = True
        l2 = np.zeros(len(E), bool)
        lv = np.flatnonzero(live)
        l2[lv] = sa[np.searchsorted(ka, (win[lv] << 24) | kk[lv])] & sb[np.searchsorted(kb, (win[lv] << 24) | k[lv])]
        nl = np.zeros(len(nk), bool)
        nl[ne[l2]] = True
        arc2 &= nl[e1] & l2[e2]
        q = np.flatnonzero(arc2)
        q = q[cyc(e1[q], ne[e2[q]], len(nk))]
        arc2 = np.zeros(len(e1), bool)
        arc2[q] = True
        l2 = np.zeros(len(E), bool)
        l2[e2[q]] = True
        same = (arc2 == arc).all() and (l2 == live).all()
        arc, live = arc2, l2
        print(f'  filter {rnd}: {int(live.sum())} edges, {int(arc.sum())} steps, {len(i)} vertical dominoes '
              f'({time.time() - t0:.0f}s)', flush=True)
        if same:
            break
    q = np.flatnonzero(arc)
    x1, x2, dh = e1[q], e2[q], dh[q]
    del e1, e2, arc, arc2, q, l2, nl, ptop, pbot
    if os.environ.get('KEY') == 'window':
        gh, gv = dh >> 6, dv >> 6
    else:
        gh, gv = dh, dv
    ov = orbit(gv, window=os.environ.get('KEY') == 'window')
    gk = np.unique(np.concatenate([gh, ov.ravel()]))
    nodes = np.unique(x1)
    assert np.array_equal(nodes, np.unique(ne[x2]))
    nu, ng, na, nb = len(nodes), len(gk), len(ka), len(kb)
    ou, og, oa, ob = 1, 1 + nu, 1 + nu + ng, 1 + nu + ng + na
    od = ob + nb                                         # delta
    nc = od + ng
    m1, m2 = len(x1), len(gv)
    print(f'DOMINO: {m1} strip rows, {m2} vertical rows, {nc} columns ({ng} domino keys)', flush=True)
    if os.environ.get('SIZE'):
        return
    full = (x1, x2, gh, gv, i, j, ov)                    # all rows, for the exact bound
    if os.environ.get('COARSE'):
        return coarse_lp(int(os.environ['COARSE']), x1, x2, gh, gv, i, j, ov, gk, ka, kb, win, k, kk, chi, ne, nodes, tab, a, b, c, TOP, BOT, t0)
    step1, step2 = np.arange(m1), np.arange(m2)          # the rows kept (all, or one per orbit)
    P = None
    if os.environ.get('SYM'):
        import strip_sym as SY
        import strip_lookahead as LA
        ss, sv = (SY.skeleton_map(tab, [f(g) for g in range(16)]) for f in (SY.swap_pair, SY.flip_pair))
        if lift:
            ss, sv, ts, tv = LA.sym_maps(PA, ss, sv)
        else:
            ts, tv = SY.vertex_maps(PA, ss, sv)
        le = np.flatnonzero(live)
        es, ev = images(le, s, c, qc, qB, lift, ts, tv)
        cs_, cf_ = (np.array([f(g) for g in range(64)], dtype=np.int64) for f in (SY.swap_col, SY.flip_col))
        nimg = lambda cm, vm: cm[na_[nodes]] * PA.nverts + np.asarray(vm, dtype=np.int64)[nv_[nodes]]   # noqa: E731
        ns, nf = np.searchsorted(nk[nodes], nimg(cs_, ts)), np.searchsorted(nk[nodes], nimg(cf_, tv))
        assert (nk[nodes][ns] == nimg(cs_, ts)).all() and (nk[nodes][nf] == nimg(cf_, tv)).all()
        ss, sv = np.asarray(ss, dtype=np.int64), np.asarray(sv, dtype=np.int64)
        find = lambda u, x: np.searchsorted(u, x)   # noqa: E731

        def pos(u, x):
            p = np.minimum(find(u, x), len(u) - 1)
            assert (u[p] == x).all(), 'the domino LP is not symmetric'
            return p
        kimg = lambda q, v: (win_img(q >> 24, v) << 24) | (sv if v else ss)[q & 0xFFFFFF]   # noqa: E731
        as_, bs_ = pos(ka, kimg(ka, 0)), pos(kb, kimg(kb, 0))
        ab, ba = pos(kb, kimg(ka, 1)), pos(ka, kimg(kb, 1))   # the vertical flip exchanges alpha and beta
        assert os.environ.get('KEY') != 'window', 'SYM needs dominoes'
        gs, gf = pos(gk, win_img(gk, 0)), pos(gk, win_img(gk, 1))
        # turning T over B upside down reverses the columns of its transpose: delta follows the left-right flip
        gh_ = pos(gk, sum(((gk >> (6 * r)) & 63) << (6 * (3 - r)) for r in range(4)))
        im_s, im_v = np.arange(nc), np.arange(nc)
        for off, a_, b_ in ((ou, ns, nf), (og, gs, gf), (od, gs, gh_)):
            im_s[off:off + len(a_)], im_v[off:off + len(b_)] = off + a_, off + b_
        im_s[oa:oa + na], im_s[ob:ob + nb] = oa + as_, ob + bs_
        im_v[oa:oa + na], im_v[ob:ob + nb] = ob + ab, oa + ba
        rep = np.minimum.reduce([np.arange(nc), im_s, im_v, im_s[im_v]])
        ucol, inv = np.unique(rep, return_inverse=True)
        P = inv                                          # column -> reduced column (all signs +)
        n1, n2 = np.searchsorted(nodes, x1), np.searchsorted(le, x2)

        def least(A_, B_, N, maps):
            key = A_.astype(np.int64) * N + B_
            return np.flatnonzero(np.logical_and.reduce([key <= (f(A_, B_)) for f in maps]))
        N = len(le)
        step1 = least(n1, n2, N, [lambda x, y: ns[x] * N + es[y], lambda x, y: nf[x] * N + ev[y],
                                  lambda x, y: ns[nf[x]] * N + es[ev[y]]])
        N2 = max(na, nb) + 1
        step2 = least(i, j, N2, [lambda x, y: as_[x] * N2 + bs_[y], lambda x, y: ba[y] * N2 + ab[x],
                                 lambda x, y: as_[ba[y]] * N2 + bs_[ab[x]]])
        print(f'SYM: {len(step1)} of {m1} strip rows, {len(step2)} of {m2} vertical rows, {len(ucol)} of {nc} columns '
              f'({time.time() - t0:.0f}s)', flush=True)
        x1, x2, gh, gv, i, j, ov = x1[step1], x2[step1], gh[step1], gv[step2], i[step2], j[step2], ov[:, step2]
        m1, m2 = len(step1), len(step2)
    r1, r2 = np.arange(m1), m1 + np.arange(m2)
    ca = oa + np.searchsorted(ka, (win[x2] << 24) | kk[x2])
    cb = ob + np.searchsorted(kb, (win[x2] << 24) | k[x2])
    short = P is not None and not os.environ.get('LONG')
    if short:
        # with gamma invariant under the exchange and the top-bottom flip, and gamma' under the exchange and the left-right
        # flip (SYM), gamma(D) = M(orbit) + c(D) - c(hD) and gamma'(D') = M(orbit) + e(D') - e(vD'): the same LP with
        # 8 and 5 entries per row instead of 6 and 19.  M sits in the column of the orbit's least domino in the block
        # of gamma, c in a block of its own at the end, e in delta's block.
        rev = lambda q: ((q & 63) << 18) | (((q >> 6) & 63) << 12) | (((q >> 12) & 63) << 6) | (q >> 18)   # noqa: E731
        mrep = np.minimum.reduce(orbit(gk))
        mcol = og + np.searchsorted(gk, mrep)            # full column of M, by position in gk
        assert (gk[mcol - og] == mrep).all()
        oc = nc                                          # block of c (reduced columns appended after the others)
        crep = np.minimum.reduce([np.arange(ng), gs, gf, gs[gf]])
        cu, cinv = np.unique(crep, return_inverse=True)
        hpos = pos(gk, rev(gk))
        vpos = pos(gk, win_img(gk, 1))
        ph, pv = np.searchsorted(gk, gh), np.searchsorted(gk, gv)
        c2n = len(ucol)
        rows = [r1] * 8 + [r2] * 5
        cols = [P[np.zeros(m1, np.int64)], P[ou + np.searchsorted(nodes, ne[x2])], P[ou + np.searchsorted(nodes, x1)], P[mcol[ph]],
                P[ca], P[cb], c2n + cinv[ph], c2n + cinv[hpos[ph]],
                P[mcol[pv]], P[oa + i], P[ob + j], P[od + pv], P[od + vpos[pv]]]
        vals = [np.full(m1, q) for q in (-1., 1., -1., 1., 1., 1., 1., -1.)] + [np.full(m2, q) for q in (-1., -1., -1., -1., 1.)]
        nc = c2n + len(cu)
        ou = P[ou]
        A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m1 + m2, nc))
        del rows, cols, vals
    if not short:
      rows = [r1] * 6 + [r2] * 19
      cols = [np.zeros(m1, np.int64), ou + np.searchsorted(nodes, ne[x2]), ou + np.searchsorted(nodes, x1),
              og + np.searchsorted(gk, gh), ca, cb] + [og + np.searchsorted(gk, o) for o in ov] + [oa + i, ob + j, od + np.searchsorted(gk, gv)] + [
          od + np.searchsorted(gk, o) for o in ov]
      vals = [-np.ones(m1), np.ones(m1), -np.ones(m1), np.ones(m1), np.ones(m1), np.ones(m1)] + [-np.ones(m2) / 8] * 8 + [-np.ones(m2)] * 3 + [np.ones(m2) / 8] * 8
      cols = np.concatenate(cols)
      if P is not None:
          cols, nc, ou = P[cols], len(ucol), P[ou]
      A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), cols)), shape=(m1 + m2, nc))
      del rows, cols, vals
    rhs = np.concatenate([-chi[x2].astype(np.float64), np.zeros(m2)])
    lo, hi = np.full(nc, -1e2), np.full(nc, 1e2)
    lo[0], hi[0] = -1, 1
    lo[ou] = hi[ou] = 0
    cv = np.zeros(nc)
    cv[0] = 1
    if os.environ.get('MARGIN'):
        # the largest mu such that chi + mu * (window outside T) still has a certificate at eta = MARGIN
        import json
        from gol_density import pairwin
        ct = pairwin.canon_table()
        T_ = np.unique(ct[[int(r) for r in json.load(open(os.environ['MARGIN_T']))]])
        lut_ = np.zeros(1 << 18, bool)
        for w_ in map(int, WIN):
            l_, m_, r_ = S.window_letters(w_)
            lut_[(l_ << 12) | (m_ << 6) | r_] = ct[w_] not in T_
        o_ = np.flatnonzero(lut_[win[x2]])
        A = sp.hstack([A, sp.csr_matrix((np.ones(len(o_)), (o_, np.zeros(len(o_), np.int64))), shape=(m1 + m2, 1))]).tocsr()
        lo, hi, cv = np.append(lo, -1.), np.append(hi, 1.), np.append(cv, -1.)
        lo[0] = hi[0] = float(os.environ['MARGIN'])
        cv[0] = 0
        nc += 1
    if os.environ.get('X0'):                             # a saved point instead of a solve
        from types import SimpleNamespace
        res = SimpleNamespace(x=np.load(os.environ['X0']), message='read from X0')
        assert len(res.x) == nc, (len(res.x), nc)
    else:
        res = S._linprog(cv, A, rhs, lo, hi, os.environ.get('METHOD', 'highspy-ipm'))
    x = np.asarray(res.x)
    if os.environ.get('SAVE_X'):
        np.save(os.environ['SAVE_X'], x)
    print(f'domino eta = {x[0]!r} (max |x| {np.abs(x).max():.3g}, worst row {float((A @ x - rhs).max()):.2g}; {res.message}; '
          f'{time.time() - t0:.0f}s)', flush=True)
    print(f'eta = {float(x[0])!r}', flush=True)
    if os.environ.get('MARGIN'):
        print(f'MARGIN at eta = {float(x[0]):.7f}: mu = {x[-1]:.6f} per window outside {os.path.basename(os.environ["MARGIN_T"])}', flush=True)
        return
    if os.environ.get('EXACT'):
        xf = x if P is None else x[P]
        if short:                                        # back to gamma and delta
            c_ = x[c2n + cinv]
            xf = np.concatenate([xf])
            g_ = x[P[mcol]] + c_ - c_[hpos]
            d_ = xf[od:od + ng]
            xf[od:od + ng], xf[og:og + ng] = d_ - d_[vpos], g_
        exact_bound(full, xf[og:og + ng], xf[ob:ob + nb], xf[od:od + ng], xf[1:1 + nu], float(x[0]), gk, na, chi, ne, nodes,
                    np.searchsorted(ka, (win[full[1]] << 24) | kk[full[1]]), np.searchsorted(kb, (win[full[1]] << 24) | k[full[1]]), t0)
    y = np.abs(np.asarray(res.ineqlin.marginals))[:m1] if getattr(res, 'ineqlin', None) is not None else None
    if y is not None and y.sum() > 0 and os.environ.get('DUAL_CLASSES'):
        # the fake's windows by class set, as strip_coupled_eta.py prints them
        import json
        from gol_density import pairwin
        ct = pairwin.canon_table()
        lut = np.full(1 << 18, -1, dtype=np.int64)
        for w_ in map(int, WIN):
            l_, m_, r_ = S.window_letters(w_)
            lut[(l_ << 12) | (m_ << 6) | r_] = ct[w_]
        cl = lut[win[x2]]
        root = os.path.join(os.path.dirname(__file__), '..', 'hpc', 'units', 'data')
        rd = lambda f: np.unique(ct[[int(r) for r in json.load(open(os.path.join(root, f)))]])   # noqa: E731
        s69, g = np.isin(cl, rd('S69_classes.json')), np.isin(cl, rd('G134_classes.json'))
        y = y / y.sum()
        print(f'dual mass by set: S69 {y[s69].sum():.4f}, G minus 69 {y[g & ~s69].sum():.4f}, outside G '
              f'{y[~g & ~s69].sum():.4f}', flush=True)


if __name__ == '__main__':
    main()
