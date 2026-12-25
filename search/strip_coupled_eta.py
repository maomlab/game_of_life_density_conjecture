"""B.3 ([BS] R.2, conj:symdepth; 2026-12-12): the strip LP with coupling columns at depth, on the arrays
pipeline.  Minimizes eta over regular potentials on the product graph of the up x down extension
skeleton, with, for each coupling table T (window code -> code), a free function g_T on the window codes
entering every window edge as g_T(Tw) - g_T(w) (as `strips.solve(couple=...)`, 2026-12-03).  Sound by
averaging over the symmetry group [BS prop:rotation]: the coupled eta bounds the density of every
configuration with windows in the set.  Dually, the surviving fakes have T-invariant window statistics
[BS prop:rotdual].

Rows only for edges on cycles of the product (SCC_ONLY: eta is a maximum cycle mean).

usage: [SYM=1] [SEA_CLASSES=T.json] [SLOPE_BASE=T.json SLOPE_M=50] [SAVE_X=x.npy] [SKEL2_CLASSES=..json [SKEL2_DEPTH=d]] [DU=d] [DD=d] [WORDS=5555,aaaa] [COUPLE=rot,flip] [BASE_CLASSES=...json] [BONUS_OUT=t [BONUS_BASE=...json]] [GENREL=up0,down0,...] [CHI_ADJ=g.npz[,g2.npz]] [G_SUPPORT=HEX,...] [RESTART=1] [SKEL_CLASSES=..json [CASCADE=1 [NO_NEST=1] | SUFFIX=1 [SUFFIX_X=1]]]
       python3 search/strip_coupled_eta.py DEPTH [CLASS_HEX+...]
COUPLE= (empty) gives the uncoupled value on the same graph, for comparison."""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')


def edge_window_codes(PA, W):
    lut = np.full(1 << 18, -1, dtype=np.int64)
    for code in map(int, W):
        l, m_, r = S.window_letters(code)
        lut[(l << 12) | (m_ << 6) | r] = code
    hx = np.flatnonzero((PA.kind == 0) & (PA.chi != 127))
    s = PA.src[hx]
    code = lut[(PA.va[s].astype(np.int64) << 12) | (PA.vb[s].astype(np.int64) << 6) | PA.c[hx].astype(np.int64)]
    assert (code >= 0).all()
    return hx, code


def restart_skeleton(sk):
    """The restart-on-death skeleton R(k, g) = step(k, g) if alive, else step(start, g) (B.13); its states
    are the original state numbers, and ``orig_tab`` keeps the original table."""
    tab = S.skeleton_table(sk)
    R = np.where(tab >= 0, tab, tab[0][None, :])

    def fn(s_, g):
        if s_ == S.DEAD:
            return S.DEAD
        n_ = int(R[s_, g])
        return S.DEAD if n_ < 0 else n_
    Rs = S.Skeleton(fn, 0, 'restart(' + sk.label + ')')
    Rs.orig_tab = tab
    return Rs


def total_restart_skeleton(sk):
    """(2026-12-13, hybrid) The restart skeleton made total: step(k, g) if alive, else step(start, g) if alive,
    else the start state.  It never dies, so it is locally sound for every window set; built from the
    sector's classes and read on a larger window set, outside windows only restart it."""
    tab = S.skeleton_table(sk)
    R0 = np.where(tab[0] >= 0, tab[0], 0)
    R = np.where(tab >= 0, tab, R0[None, :])

    def fn(s_, g):
        if s_ == S.DEAD:
            return S.DEAD
        return int(R[s_, g])
    Rs = S.Skeleton(fn, 0, 'total-restart(' + sk.label + ')')
    Rs.orig_tab = tab
    return Rs


def drop_restart_edges(PA, sk):
    """Remove the step edges on which either copy restarts (the original step is dead)."""
    tab = sk.orig_tab
    korig = np.array([int(x) if x != S.DEAD else -1 for x in sk.states], dtype=np.int64)
    TOP, BOT = S._topbot()
    k0, kk0 = korig[PA.k], korig[PA.kk]
    rs = (PA.kind == 0) & ((tab[k0, TOP[PA.c]] < 0) | (tab[kk0, BOT[PA.c]] < 0))
    print(f'RESTART: {PA.nverts} vertices, {PA.nedges} edges, {int(rs.sum())} restart edges dropped', flush=True)
    keep = ~rs
    for f in ('src', 'dst', 'kind', 'k', 'kk', 'c', 'chi'):
        setattr(PA, f, getattr(PA, f)[keep])
    return PA


LETTER_PHI = int(os.environ.get('LETTER_PHI') or 0)


def _signed_orbits(n_, maps, signs):
    """Orbits of the group {1, a, b, ab} (commuting involutions a, b given as index maps on range(n_)) acting
    with signs (+1, s_a, s_b, s_a s_b): rep (smallest member), sign (x_j = sign_j x_rep), zero (forced 0)."""
    ja, jb = maps
    j0 = np.arange(n_)
    mem = np.stack([j0, ja, jb, ja[jb]])
    sgn = np.array([1, signs[0], signs[1], signs[0] * signs[1]])
    zero = np.zeros(n_, dtype=bool)
    for a_ in range(4):
        for b_ in range(a_ + 1, 4):
            zero |= (mem[a_] == mem[b_]) & (sgn[a_] != sgn[b_])
    which = np.argmin(mem, axis=0)
    return mem.min(axis=0), sgn[which], zero


def sym_fold(PA, tab_, E, vs, keys_phi, names, Wc, o_h, o_phi, o_g, nvar):
    """(2026-12-19) SYM=1 for the floating LP: the coupled LP is invariant under the generation swap s and the
    vertical flip v (search/strip_sym.py: h(tau u) = h(u), phi(s k, swap g) = phi(k, g), phi(v k, flip g) =
    -phi(k, g)); on the coupling columns s acts by g_T(w) = g_T(s w), and v by g_T(w) = g_{vTv}(v w) with
    v rot v = rot^-1, whose term is that of rot with g_rot^-1 = -g_rot o rot: g_rot(w) = -g_rot(rot v w), and
    g_flip(w) = g_flip(v w) (v flip v = flip; both checked on the codes).  Averaging an optimal point over the
    group gives an optimal symmetric point, so eta is unchanged; rows: one per edge orbit (about 4x fewer).
    Returns (erep: per E the index of its orbit's representative in E, osize, P: nvar x nred)."""
    import strip_sym as SY
    sig_s = SY.skeleton_map(tab_, [SY.swap_pair(g) for g in range(16)])
    sig_v = SY.skeleton_map(tab_, [SY.flip_pair(g) for g in range(16)])
    lift_ = getattr(PA, 'lifted', None)
    if lift_ is None:
        ts, tv = SY.vertex_maps(PA, sig_s, sig_v)
    else:                                  # (2026-12-24) LOOKAHEAD: several edges per letter, told apart by the counters
        import strip_lookahead as LA
        sig_s, sig_v, ts, tv = LA.sym_maps(PA, sig_s, sig_v)
    cs = np.array([SY.swap_col(d) for d in range(64)], dtype=np.int64)
    cf = np.array([SY.flip_col(d) for d in range(64)], dtype=np.int64)
    B_ = lift_['B'] if lift_ else 1
    q_ = lift_['q'][E].astype(np.int64) if lift_ else 0
    ekey = (PA.src[E].astype(np.int64) * 64 + PA.c[E]) * (B_ * B_) + q_
    order = np.argsort(ekey)
    sk_ = ekey[order]

    def eimg(vmap, cmap, qi):
        img = (vmap[PA.src[E]].astype(np.int64) * 64 + cmap[PA.c[E].astype(np.int64)]) * (B_ * B_) + qi
        pos = np.minimum(np.searchsorted(sk_, img), len(sk_) - 1)
        assert (sk_[pos] == img).all(), 'the cycle edges are not closed under the symmetry'
        return order[pos]
    if lift_ is None:
        es, ev = eimg(ts, cs, 0), eimg(tv, cf, 0)
    else:
        ls_, lv_ = lift_['cs'], lift_['cv']
        es = eimg(ts, cs, ls_[q_ // B_] * B_ + ls_[q_ % B_])
        ev = eimg(tv, cf, lv_[q_ % B_] * B_ + lv_[q_ // B_])
    mem = np.sort(np.stack([np.arange(len(E)), es, ev, es[ev]]), axis=0)
    erep = mem[0]
    osize = 1 + (np.diff(mem, axis=0) != 0).sum(axis=0)
    # columns
    cols_r, rows_f, vals = [np.array([0])], [np.array([0])], [np.array([1.0])]
    nr = 1
    # h: vertex orbits (sign +)
    vpos = lambda v: np.searchsorted(vs, v)    # noqa: E731
    hrep, hsgn, hz = _signed_orbits(len(vs), (vpos(ts[vs]), vpos(tv[vs])), (1, 1))
    assert (vs[vpos(ts[vs])] == ts[vs]).all() and (vs[vpos(tv[vs])] == tv[vs]).all()
    groups = [(o_h, hrep, hsgn, hz)]
    gsw = np.array([SY.swap_pair(g) for g in range(16)])
    gfl = np.array([SY.flip_pair(g) for g in range(16)])
    kpos = lambda x: np.searchsorted(keys_phi, x)   # noqa: E731
    ims, imv = sig_s[keys_phi // 16] * 16 + gsw[keys_phi % 16], sig_v[keys_phi // 16] * 16 + gfl[keys_phi % 16]
    assert (keys_phi[np.minimum(kpos(ims), len(keys_phi) - 1)] == ims).all()
    assert (keys_phi[np.minimum(kpos(imv), len(keys_phi) - 1)] == imv).all()
    groups.append((o_phi,) + _signed_orbits(len(keys_phi), (kpos(ims), kpos(imv)), (1, -1)))
    if names:
        lut = np.full(1 << 18, -1, dtype=np.int64)
        lets = np.array([S.window_letters(int(w)) for w in range(pairwin.NCODES)], dtype=np.int64)
        lut[(lets[:, 0] << 12) | (lets[:, 1] << 6) | lets[:, 2]] = np.arange(pairwin.NCODES)
        s_tab = lut[(cs[lets[:, 0]] << 12) | (cs[lets[:, 1]] << 6) | cs[lets[:, 2]]]
        v_tab = lut[(cf[lets[:, 0]] << 12) | (cf[lets[:, 1]] << 6) | cf[lets[:, 2]]]
        assert (s_tab >= 0).all() and (v_tab >= 0).all()
        wpos = lambda w: np.searchsorted(Wc, w)    # noqa: E731
        o_ = o_g
        for nm_, T in zip(names, S.symmetry_tables(names)):
            Tinv = np.empty_like(T)
            Tinv[T] = np.arange(len(T))
            assert (s_tab[T[s_tab[Wc]]] == T[Wc]).all(), 's does not commute with ' + nm_
            if nm_ == 'rot':
                assert (v_tab[T[v_tab[Wc]]] == Tinv[Wc]).all(), 'v rot v != rot^-1'
                mv, sv_ = T[v_tab[Wc]], -1
            elif nm_ == 'flip':
                assert (v_tab[T[v_tab[Wc]]] == T[Wc]).all(), 'v flip v != flip'
                mv, sv_ = v_tab[Wc], 1
            else:
                raise ValueError(f'SYM: coupling {nm_} not handled')
            for img_ in (s_tab[Wc], mv):
                assert (Wc[np.minimum(wpos(img_), len(Wc) - 1)] == img_).all(), 'window set not closed'
            groups.append((o_,) + _signed_orbits(len(Wc), (wpos(s_tab[Wc]), wpos(mv)), (1, sv_)))
            o_ += len(Wc)
        assert o_ == nvar
    for off_, rep_, sgn_, z_ in groups:
        keep_ = ~z_
        u_, inv_ = np.unique(rep_[keep_], return_inverse=True)
        rows_f.append(off_ + np.flatnonzero(keep_))
        cols_r.append(nr + inv_)
        vals.append(sgn_[keep_].astype(float))
        nr += len(u_)
    P = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows_f), np.concatenate(cols_r))), shape=(nvar, nr))
    return erep, osize, P


def partner_filter(PA, E, t0):
    """(2026-12-24) The cycle edges that can occur with positive frequency: an edge reads three letters of its bottom row
    pair in some skeleton state, and the strip below reads the same letters of the same row pair, in the same state, as
    its top pair.  So every edge needs a partner below and, likewise, one above, among the edges that remain, and the
    edges that remain must lie on cycles of what remains.  Iterated to the greatest fixed point.  Sound: in a
    translation-invariant limit of configurations the edges of positive frequency have all of this."""
    TOP, BOT = S._topbot()
    s = PA.src[E]
    a, b, c = PA.va[s], PA.vb[s], PA.c[E]
    pat = lambda t: (t[a].astype(np.int64) << 8) | (t[b].astype(np.int64) << 4) | t[c].astype(np.int64)  # noqa: E731
    big = int(max(PA.k[E].max(), PA.kk[E].max())) + 1
    kt = pat(TOP) * big + PA.k[E]
    kb = pat(BOT) * big + PA.kk[E]
    del a, b, c
    # dense numbers for the (letters, state) keys, so that a round needs no sorting
    size = 4096 * big
    n0, it = len(E), 0
    while True:
        it += 1
        ht, hb = np.zeros(size, dtype=bool), np.zeros(size, dtype=bool)
        ht[kt] = True
        hb[kb] = True
        q = np.flatnonzero(hb[kt] & ht[kb])
        e = E[q]
        u, v = PA.src[e], PA.dst[e]
        _, lab = connected_components(sp.csr_matrix((np.ones(len(e), np.int8), (u, v)), shape=(PA.nverts, PA.nverts)),
                                      directed=True, connection='strong')
        sz = np.bincount(lab)
        q = q[(lab[u] == lab[v]) & ((sz[lab[u]] > 1) | (u == v))]
        done = len(q) == len(E)
        E, kt, kb = E[q], kt[q], kb[q]
        if done:
            break
    print(f'PARTNER: {len(E)} of {n0} cycle edges have partners above and below ({it} rounds, {time.time() - t0:.0f}s)', flush=True)
    return E


def build(depth, extra, names, du=None, dd=None, t0=None, fold=False, arrays_only=False):
    """The coupled LP on the cycle edges of the product graph (returns a dict; used by
    search/strip_coupled_exact.py).  Columns: eta, h on cycle vertices, phi keys, g_T per window code."""
    t0 = t0 or time.time()
    du = depth if du is None else du
    dd = depth if dd is None else dd
    base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
    classes = base + [c for c in extra if c not in base]
    adm = np.flatnonzero(pairwin.admissible_table())
    W = np.intersect1d(pairwin.class_members(classes), adm)
    if os.environ.get('SKEL_CLASSES'):
        # (2026-12-13, hybrid) the skeleton of a sector (its classes' windows) with total restart, read on the
        # whole window set W: outside windows restart the sector runs; no edge is dropped
        sc_ = [int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
        Wsk = np.intersect1d(pairwin.class_members(sc_), adm)
        if os.environ.get('CASCADE'):
            # (2026-12-14) the cascade: every depth 1..du, total and nested restarts (search/strip_cascade_skel.py)
            from strip_cascade_skel import cascade_skeleton
            # (2026-12-19, [CA] I.3) memory across deaths: RECENCY=L[:J[:label]] (strip_cascade_skel.scarred_cascade)
            from strip_cascade_skel import recency_from_env
            rec_ = recency_from_env()
            sk = cascade_skeleton(Wsk, W, du, nested=not os.environ.get('NO_NEST'), log=lambda m: print(m, flush=True),
                                  recency=rec_)
            if rec_:
                print(f'RECENCY: counter to {rec_[0]} after restarts at depth <= {rec_[1]}, label {rec_[2]}'
                      + (f', then modulo {rec_[3]}' if rec_[3] > 1 else ''), flush=True)
            print(f'SKEL_CLASSES: cascade skeleton of {len(sc_)} classes ({len(Wsk)} windows), depths 1..{du}', flush=True)
        elif os.environ.get('SUFFIX'):
            # (2026-12-24, [SG] N.1) restarts from the longest live suffix (search/strip_suffix_skel.py); SUFFIX=r > 1
            # caps the number of threads at r, SUFFIX=1: no cap; with SUFFIX_X=1 side by side with the cascade
            # (and its RECENCY), so that the result refines the cascade's
            from strip_suffix_skel import suffix_skeleton
            r_ = int(os.environ['SUFFIX'])
            sk = suffix_skeleton(Wsk, W, du, cap=0 if r_ == 1 else r_, log=lambda m: print(m, flush=True))
            if os.environ.get('SUFFIX_X'):
                from strip_cascade_skel import cascade_skeleton
                sk = S.product_skeleton(cascade_skeleton(Wsk, W, du, nested=True, log=lambda m: print(m, flush=True)), sk)
            print(f'SKEL_CLASSES: live-suffix skeleton of {len(sc_)} classes ({len(Wsk)} windows), depths 1..{du}', flush=True)
        else:
            sk = total_restart_skeleton(S.product_skeleton(S.extension_skeleton(Wsk, du, 'up'),
                                                           S.extension_skeleton(Wsk, dd, 'down')))
            print(f'SKEL_CLASSES: skeleton of {len(sc_)} classes ({len(Wsk)} windows), total restart', flush=True)
    else:
        sk = S.product_skeleton(S.extension_skeleton(W, du, 'up'), S.extension_skeleton(W, dd, 'down'))
    layers_ = [sk]
    if os.environ.get('SKEL2_CLASSES'):
        # (2026-12-16, item 12) a second cascade, run side by side with the first (product of total automata:
        # total, so sound on any window set).  The cascade never rejects on all windows; what it gives the LP
        # is information for the potentials (how deep the row pair extends inside a sector).  The second
        # cascade adds that information for another sector, e.g. the outside classes, where the strict
        # bound 1/2 - 1/86 holds.  SKEL2_DEPTH: its depth (default the first's).
        from strip_cascade_skel import cascade_skeleton
        sc2 = [int(r) for r in json.load(open(os.environ['SKEL2_CLASSES']))]
        Wsk2 = np.intersect1d(pairwin.class_members(sc2), adm)
        d2_ = int(os.environ.get('SKEL2_DEPTH', du))
        sk2 = cascade_skeleton(Wsk2, W, d2_, nested=True, log=lambda m: print(m, flush=True))
        sk = S.product_skeleton(sk, sk2)
        layers_.append(sk)
        print(f'SKEL2_CLASSES: x cascade skeleton of {len(sc2)} classes ({len(Wsk2)} windows), depths 1..{d2_}', flush=True)
    if os.environ.get('FORBID'):
        # (2026-12-16, [CR] I.1) sound pruning on all windows: D_w rejects a row-pair word with a factor of
        # width w that has no admissible row above or below (search/strip_forbid.py); product with the skeleton
        from strip_forbid import forbid_factor     # FORBID_SPLIT=1: D_w^up x D_w^down (Lean ProdCert form)
        sk = S.product_skeleton(sk, forbid_factor(int(os.environ['FORBID']), log=lambda m: print(m, flush=True)))
        layers_.append(sk)
    if os.environ.get('GENREL'):
        # (2026-12-13) generation-relaxed depth-1 extension automata (strips.extension_skeleton_gen),
        # e.g. GENREL=up0,down0: small sound pruning for large window sets
        parts = [S.extension_skeleton_gen(W, int(x[-1]), x[:-1]) for x in os.environ['GENREL'].split(',')]
        sk = S.product_skeleton(sk, *parts)
    if os.environ.get('WORDS'):
        sk = S.with_words_env(sk)
    if os.environ.get('RESTART'):
        # (2026-12-13, B.13) restart-tolerant: run the skeleton with restart-on-death and drop the restart
        # edges before the cycle test (restarts happen boundedly often per row); see search/strip_restart_product.py
        sk = restart_skeleton(sk)
    tab_ = S.skeleton_table(sk)
    sea_ = None
    if os.environ.get('SEA_CLASSES'):
        sea_ = np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(os.environ['SEA_CLASSES']))]), W)
    PA = S.build_product_arrays(W, sk, emit=sea_)
    if os.environ.get('LOOKAHEAD'):
        # (2026-12-24, [SG] N.2) columns until the next restart, capped (search/strip_lookahead.py)
        import strip_lookahead as LA
        assert os.environ.get('RECENCY') and not os.environ.get('GENREL') and not os.environ.get('WORDS')
        m0_ = PA.nedges
        e0_ = None
        if os.environ.get('PARTNER'):       # filter before the lift as well: far fewer edges to lift
            _, lab = connected_components(sp.csr_matrix((np.ones(m0_, np.int8), (PA.src, PA.dst)), shape=(PA.nverts,) * 2),
                                          directed=True, connection='strong')
            sz = np.bincount(lab)
            e0_ = np.flatnonzero((lab[PA.src] == lab[PA.dst]) & ((sz[lab[PA.src]] > 1) | (PA.src == PA.dst)))
            del lab
            e0_ = partner_filter(PA, e0_, t0)
        PA = LA.lift(PA, LA.restart_flags(sk, layers_), int(os.environ['LOOKAHEAD']), e0_)
        print(f'LOOKAHEAD: cap {os.environ["LOOKAHEAD"]}, {m0_} product edges -> {PA.nedges} lifted', flush=True)
    if os.environ.get('MIRROR'):
        # (2026-12-24, [SG] N.2) the cascade of depth MIRROR reading from right to left (strip_lookahead.lift_mirror)
        import strip_lookahead as LA
        from strip_cascade_skel import cascade_table
        m0_, Tm_ = PA.nedges, cascade_table(Wsk, W, int(os.environ['MIRROR']), True, None, {})[0]
        PA = LA.lift_mirror(PA, Tm_)
        print(f'MIRROR: depth {os.environ["MIRROR"]}, {Tm_.shape[0]} states, {m0_} product edges -> {PA.nedges} lifted', flush=True)
    extra_ret = {'tab': tab_}
    if os.environ.get('RESTART'):
        PA = drop_restart_edges(PA, sk)
        if os.environ.get('DUAL_RESTART'):
            extra_ret['korig'] = np.array([int(x) if x != S.DEAD else -1 for x in sk.states], dtype=np.int64)
            extra_ret['K0'] = sk.orig_tab.shape[0]
            sk0_ = S.product_skeleton(S.extension_skeleton(W, du, 'up'), S.extension_skeleton(W, dd, 'down'))
            S.skeleton_table(sk0_)
            extra_ret['PA_plain'] = S.build_product_arrays(W, sk0_)
    m, n = PA.nedges, PA.nverts
    if os.environ.get('SEA_CLASSES'):
        # (2026-12-24, [SG] Q.1) the sea of T inside the product of W: the edges on cycles all of whose windows
        # are in T, with the vertices reached by strips that may have read any window of W before (so pairs of runs
        # that never occur when T is read alone).  Its value is between eta(T) and eta(W) [SG eq:seabounds]
        st_ = np.unique(pairwin.canon_table()[[int(r) for r in json.load(open(os.environ['SEA_CLASSES']))]])
        cl_ = S.edge_window_classes(PA, W)
        in_ = np.isin(cl_, st_)
        es_ = np.flatnonzero(in_)
        G = sp.csr_matrix((np.ones(len(es_), dtype=np.int8), (PA.src[es_], PA.dst[es_])), shape=(n, n))
        print(f'SEA_CLASSES: {len(st_)} classes, {len(es_)} edges read them (the only ones built)', flush=True)
        del cl_
    else:
        in_ = None
        G = sp.csr_matrix((np.ones(m), (PA.src, PA.dst)), shape=(n, n))
    _, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab)
    keep = (lab[PA.src] == lab[PA.dst]) & ((sz[lab[PA.src]] > 1) | (PA.src == PA.dst))
    if in_ is not None:
        keep &= in_
    print(f'{len(classes)} classes, {len(W)} windows, depth ({du},{dd}){" x words" if os.environ.get("WORDS") else ""}: '
          f'K {sk.K}, {n} vertices, {m} edges, {int(keep.sum())} on cycles ({time.time() - t0:.0f}s)', flush=True)
    E = np.flatnonzero(keep)
    if os.environ.get('PARTNER'):
        E = partner_filter(PA, E, t0)
    if arrays_only:                        # (2026-12-24) the product and its cycle edges, no LP (strip_domino.py)
        return dict(PA=PA, E=E, W=W, K=sk.K, tab=tab_)
    TOP, BOT = S._topbot()
    step = PA.kind[E] == 0
    assert step.all(), 'a terminal edge on a cycle'
    k, kk, c = PA.k[E].astype(np.int64), PA.kk[E].astype(np.int64), PA.c[E]
    gt, gb = TOP[c], BOT[c]
    keys_phi = np.unique(np.concatenate([k * 16 + gt, kk * 16 + gb]))
    if LETTER_PHI:
        # (2026-12-13, gauge test) LETTER_PHI=1: phi(k, g) = alpha_g, the skeleton only prunes and the
        # potentials are those of depth 0 (plus the vertex potentials h); certificates sharing alpha switch at
        # O(1) cost per block.  LETTER_PHI=2 / 3: phi on the last 2 / 3 pair letters (a sliding window, which
        # synchronizes after 2 / 3 letters whatever the skeleton state)
        vb_, va_ = PA.vb[PA.src[E]].astype(np.int64), PA.va[PA.src[E]].astype(np.int64)
        if LETTER_PHI == 1:
            kt_, kb_ = np.zeros_like(k), np.zeros_like(kk)
        elif LETTER_PHI == 2:
            kt_, kb_ = TOP[vb_], BOT[vb_]
        else:
            kt_, kb_ = TOP[va_] * 16 + TOP[vb_], BOT[va_] * 16 + BOT[vb_]
        k, kk = kt_.astype(np.int64), kb_.astype(np.int64)
        keys_phi = np.unique(np.concatenate([k * 16 + gt, kk * 16 + gb]))
    vs = np.unique(np.concatenate([PA.src[E], PA.dst[E]]))
    nh = len(vs)
    o_h, o_phi = 1, 1 + nh
    o_g = o_phi + len(keys_phi)
    fold_ = None
    if fold:
        assert not LETTER_PHI and not os.environ.get('CHI_ADJ') and not os.environ.get('BONUS_OUT')
        nvar_ = o_g + len(names) * len(np.asarray(W))
        erep_, osize_, P_ = sym_fold(PA, tab_, E, vs, keys_phi, names, np.asarray(W, dtype=np.int64), o_h, o_phi, o_g,
                                     nvar_)
        isrep_ = erep_ == np.arange(len(E))
        fold_ = dict(E_full=E, hasx_full=PA.chi[E] != 127, row_of=np.searchsorted(np.flatnonzero(isrep_), erep_),
                     osize=osize_, P=P_)
        E = E[isrep_]
        k, kk, c = PA.k[E].astype(np.int64), PA.kk[E].astype(np.int64), PA.c[E]
        gt, gb = TOP[c], BOT[c]
        print(f'SYM: {len(E)} of {len(fold_["E_full"])} cycle rows (edge orbits), {P_.shape[1]} of {nvar_} columns '
              f'({time.time() - t0:.0f}s)', flush=True)
    hcol = lambda v: o_h + np.searchsorted(vs, v)                                 # noqa: E731
    pcol = lambda a, g: o_phi + np.searchsorted(keys_phi, a * 16 + g)              # noqa: E731
    r = np.arange(len(E))
    hasx = PA.chi[E] != 127
    rows = [r, r, r, r, r[hasx]]
    cols = [hcol(PA.dst[E]), hcol(PA.src[E]), pcol(kk, gb), pcol(k, gt), np.zeros(int(hasx.sum()), dtype=np.int64)]
    vals = [np.ones(len(E)), -np.ones(len(E)), -np.ones(len(E)), np.ones(len(E)), -np.ones(int(hasx.sum()))]
    nvar = o_g
    tabs, code = [], None
    Wg = np.asarray(W, dtype=np.int64)                 # the window codes that carry g (G_SUPPORT restricts)
    if names:
        tabs = S.symmetry_tables(names)
        hx_all, code_all = edge_window_codes(PA, W)
        pos = np.full(m, -1, dtype=np.int64)
        pos[hx_all] = np.arange(len(hx_all))
        ex = np.flatnonzero(hasx)
        code = code_all[pos[E[ex]]]
        Wc = np.asarray(W, dtype=np.int64)
        sel = np.ones(len(ex), dtype=bool)
        if os.environ.get('G_SUPPORT'):
            # (2026-12-13) g only on the windows of these classes (a union of classes is closed under
            # the coupling tables, so w is in the support iff T w is)
            sup = np.unique(pairwin.canon_table()[[int(x, 16) for x in os.environ['G_SUPPORT'].split(',')]])
            Wc = Wc[np.isin(pairwin.canon_table()[Wc], sup)]
            Wg = Wc
            sel = np.isin(code, Wc)
            print(f'G_SUPPORT: g on {len(Wc)} window codes, {int(sel.sum())} of {len(ex)} cycle window edges', flush=True)
        for T in tabs:
            img = T[code].astype(np.int64)
            assert np.isin(img[sel], Wc).all(), 'window set not closed under the coupling'
            gc = lambda w: nvar + np.searchsorted(Wc, w)   # noqa: E731
            rows += [r[ex][sel], r[ex][sel]]
            cols += [gc(code[sel]), gc(img[sel])]
            vals += [-np.ones(int(sel.sum())), np.ones(int(sel.sum()))]
            nvar += len(Wc)
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(len(E), nvar))
    A.sum_duplicates()
    rhs = np.where(hasx, -PA.chi[E].astype(np.float64), 0.0)
    if os.environ.get('CHI_ADJ'):
        # (2026-12-13) fixed coupling: excess chi + sum_T [g_T(T w) - g_T(w)] with g read from files of
        # search/strip_coupled_sparse.py (SAVE=); sound for any g (D4 averaging), so a g found on a small
        # proxy can be carried to a larger window set as a fixed excess adjustment
        hx_all_, code_all_ = edge_window_codes(PA, W)
        pos_ = np.full(m, -1, dtype=np.int64)
        pos_[hx_all_] = np.arange(len(hx_all_))
        ex_ = np.flatnonzero(hasx)
        code_ = code_all_[pos_[E[ex_]]]
        adj_ = np.zeros(len(ex_))
        for f_ in os.environ['CHI_ADJ'].split(','):
            z_ = np.load(f_)
            Wf_, gf_ = z_['W'].astype(np.int64), z_['g']
            for ti_, nm_ in enumerate(str(x) for x in z_['names']):
                T_ = S.symmetry_tables([nm_])[0]
                gt_ = np.zeros(pairwin.NCODES)
                gt_[Wf_] = gf_[ti_ * len(Wf_):(ti_ + 1) * len(Wf_)]
                adj_ += gt_[T_[code_]] - gt_[code_]
        rhs[ex_] -= adj_
        print(f'CHI_ADJ: fixed coupling from {os.environ["CHI_ADJ"]}: {int((np.abs(adj_) > 1e-9).sum())} of {len(ex_)} '
              f'cycle window edges adjusted', flush=True)
    if os.environ.get('BONUS_OUT'):
        # (2026-12-12) Peierls bonus: excess chi + t on every window whose class is not in BONUS_BASE
        # (default: the 165), i.e. kappa >= t for the outside windows when eta stays at its value
        t_ = float(os.environ['BONUS_OUT'])
        bb_ = os.environ.get('BONUS_BASE', os.path.join(ROOT, 'runs/strip-eps3-A3x3/union_A3x3_eps3_classes.json'))
        base_ = np.unique(pairwin.canon_table()[[int(x) for x in json.load(open(bb_))]])
        cls_ = S.edge_window_classes(PA, W)[E]
        out_ = hasx & ~np.isin(cls_, base_)
        rhs = rhs - t_ * out_
        print(f'BONUS_OUT {t_}: {int(out_.sum())} of {int(hasx.sum())} cycle window edges read a class outside the base', flush=True)
    lo, hi = np.full(nvar, -1e3), np.full(nvar, 1e3)
    lo[0], hi[0] = -1.0, 1.0
    st = np.flatnonzero(PA.vtype == 0)
    if len(st) and np.isin(st[0], vs):
        lo[hcol(st[:1])] = hi[hcol(st[:1])] = 0.0
    else:
        lo[o_h] = hi[o_h] = 0.0      # gauge: one h per strongly connected component would do; one suffices for eta
    if fold_ is not None:
        # the reduced LP: columns y with x = P y; the box (+-1e3, eta in [-1, 1]) and the gauge carry over
        P_ = fold_['P']
        Pc_ = P_.tocsc()
        first_ = Pc_.indices[Pc_.indptr[:-1]]          # a full column of each reduced column
        assert (np.diff(Pc_.indptr) > 0).all()
        fixed_ = (lo == hi)
        fold_['lo_full'], fold_['hi_full'] = lo, hi
        A = (A @ P_).tocsr()
        lo, hi = lo[first_].copy(), hi[first_].copy()
        fz_ = np.unique(np.asarray(P_[np.flatnonzero(fixed_)].nonzero()[1]))
        lo[fz_] = hi[fz_] = 0.0
        lo[0], hi[0] = -1.0, 1.0
    slope_ = None
    if os.environ.get('SLOPE_BASE'):
        # (2026-12-24, [SG] Q.3, rem:truncated) the truncated defect slope: minimize eta + lambda / M over
        # certificates of the excess chi - lambda 1[window outside T] with eta >= 0 (SLOPE_BASE = T, SLOPE_M = M).  Dually
        # the largest value of a fake whose defect frequency is exactly 1/M: V(1/M), with V concave, V(0) the sea
        # value.  lambda is the last column of the LP.
        sb_ = np.unique(pairwin.canon_table()[[int(r) for r in json.load(open(os.environ['SLOPE_BASE']))]])
        # classes per row, without a second pass over all edges
        lut_ = np.full(1 << 18, -1, dtype=np.int64)
        ct_ = pairwin.canon_table()
        for w_ in map(int, W):
            l_, m__, r__ = S.window_letters(w_)
            lut_[(l_ << 12) | (m__ << 6) | r__] = ct_[w_]
        sv_ = PA.src[E]
        cl_ = lut_[(PA.va[sv_].astype(np.int64) << 12) | (PA.vb[sv_].astype(np.int64) << 6) | PA.c[E].astype(np.int64)]
        out_ = hasx & ~np.isin(cl_, sb_)
        A = sp.hstack([A, sp.csr_matrix(-out_.astype(np.float64)[:, None])], format='csr')
        lo, hi = np.append(lo, -1e3), np.append(hi, 1e3)
        lo[0] = 0.0
        slope_ = dict(M=float(os.environ.get('SLOPE_M', 50)), out=out_)
        print(f'SLOPE: M = {slope_["M"]:g}, {int(out_.sum())} of {len(E)} rows read a window outside the '
              f'{len(sb_)} base classes', flush=True)
    print(f'LP: {A.shape[0]} rows, {A.shape[1]} columns, coupling {names or "none"} ({time.time() - t0:.0f}s)', flush=True)
    return dict(slope=slope_, PA=PA, W=W, E=E, A=A, rhs=rhs, lo=lo, hi=hi, vs=vs, keys_phi=keys_phi, o_h=o_h, o_phi=o_phi,
                o_g=o_g, nvar=nvar, tabs=tabs, names=names, hasx=hasx, code=code, classes=classes, K=sk.K, Wg=Wg,
                fold=fold_, **extra_ret)


def main():
    t0 = time.time()
    depth = int(sys.argv[1])
    du, dd = int(os.environ.get('DU', depth)), int(os.environ.get('DD', depth))
    extra = [int(x, 16) for x in sys.argv[2].split('+')] if len(sys.argv) > 2 and sys.argv[2] else []
    names = [x for x in os.environ.get('COUPLE', 'rot,flip').split(',') if x]
    L = build(depth, extra, names, du, dd, t0, fold=bool(os.environ.get('SYM')))
    cvec = np.zeros(L['A'].shape[1])
    cvec[0] = 1.0
    if L['slope']:
        cvec[-1] = 1.0 / L['slope']['M']
    res = S._linprog(cvec, L['A'], L['rhs'], L['lo'], L['hi'], os.environ.get('METHOD', 'highspy-ipm'))
    if L['slope'] and res.x is not None:
        lam_, M_ = float(res.x[-1]), L['slope']['M']
        mu_ = np.abs(np.asarray(res.ineqlin.marginals))[:len(L['E'])]
        print(f'slope: lambda = {lam_!r}, eta = {float(res.x[0])!r}, V(1/{M_:g}) = eta + lambda/M = '
              f'{float(res.x[0]) + lam_ / M_!r}; dual: weight {mu_[L["hasx"]].sum():.6g}, outside '
              f'{mu_[L["slope"]["out"]].sum():.6g}', flush=True)
        res.x = np.asarray(res.x)[:-1]                 # the layout of the plain LP; lambda is on the line above
    if L['fold'] is not None and res.x is not None:
        # (2026-12-19) back to the full layout: x = P y; the dual of an orbit row spread evenly over its edges
        F_ = L['fold']
        res.x = np.asarray(F_['P'] @ np.asarray(res.x, dtype=np.float64)).ravel()
        mr_ = np.asarray(res.ineqlin.marginals, dtype=np.float64)
        res.ineqlin.marginals = mr_[F_['row_of']] / F_['osize']
        L['E'], L['hasx'] = F_['E_full'], F_['hasx_full']
    print(f'eta = {float(res.x[0]) if res.x is not None else None!r} ({res.message}; {time.time() - t0:.0f}s)', flush=True)
    if os.environ.get('SAVE_X') and res.x is not None:
        # (2026-12-15) the primal point, for search/strip_coupled_exact.py X0= (a certified bound from it: the
        # exact max cycle mean of the rounded potentials and coupling; the same LP layout, eta in column 0)
        np.save(os.environ['SAVE_X'], np.asarray(res.x, dtype=np.float64))
        print(f'primal point saved to {os.environ["SAVE_X"]} ({L["nvar"]} columns)', flush=True)
    if os.environ.get('DUMP_DUAL') and res.x is not None:
        # (2026-12-13, [WS] W.3) the optimal dual on the product edges (zero off the cycle rows), for
        # search/strip_fake_words.py (top versus bottom word statistics of the fake)
        dd_ = np.zeros(L['PA'].nedges)
        dd_[L['E']] = np.abs(np.asarray(res.ineqlin.marginals))[:len(L['E'])]
        if L['PA'].nedges > 5_000_000:
            # (2026-12-16) large products: only the entries above 1e-10 of the largest (sparse; loaders
            # rebuild the dense vector with strip_fake_diag.load_dual)
            nz = np.flatnonzero(dd_ > 1e-10 * dd_.max())
            np.savez(os.environ['DUMP_DUAL'], n=L['PA'].nedges, idx=nz.astype(np.int64),
                     val=dd_[nz].astype(np.float32), eta=res.x[0])
        else:
            np.savez(os.environ['DUMP_DUAL'], dual=dd_, eta=res.x[0])
        print(f'dual saved to {os.environ["DUMP_DUAL"]} (mass {dd_.sum():.4g} on {int((dd_ > 0).sum())} edges)', flush=True)
    if os.environ.get('DUAL_RESTART') and res.x is not None and os.environ.get('RESTART'):
        # (2026-12-13, B.13) how much of the optimal fake lies on vertices that only restarts reach: map each
        # restart-product vertex to the original skeleton states and look it up in the plain product
        du = np.abs(np.asarray(res.ineqlin.marginals))
        PAr = L['PA']
        sk_ = PAr.sk if hasattr(PAr, 'sk') else None
        ko = L['korig']
        E_ = L['E']
        vr = PAr.src[E_]
        key_r = ((PAr.va[vr].astype(np.int64) * 64 + PAr.vb[vr]) * L['K0'] + ko[PAr.vk[vr]]) * L['K0'] + ko[PAr.vkk[vr]]
        PAp = L['PA_plain']
        vp = np.flatnonzero(PAp.vtype == 4)
        key_p = np.unique(((PAp.va[vp].astype(np.int64) * 64 + PAp.vb[vp]) * L['K0'] + PAp.vk[vp]) * L['K0'] + PAp.vkk[vp])
        inplain = np.isin(key_r, key_p)
        tot = du.sum()
        print(f'dual mass on edges leaving plain-product vertices: {du[inplain].sum() / tot:.4f}; on restart-only vertices: '
              f'{du[~inplain].sum() / tot:.4f} ({int((~inplain).sum())} of {len(E_)} cycle edges start at restart-only vertices)', flush=True)
    if os.environ.get('DUAL_CLASSES') and res.x is not None:
        # (2026-12-13) the window classes of the optimal fake: dual mass per class on the window edges
        from collections import Counter
        du = np.abs(np.asarray(res.ineqlin.marginals))
        hasx = L['hasx']
        cls = S.edge_window_classes(L['PA'], L['W'])[L['E']]
        tot = du[hasx].sum()
        cnt = Counter()
        for c_, d_ in zip(cls[hasx], du[hasx]):
            if d_ > 1e-9:
                cnt[int(c_)] += float(d_)
        print(f'dual mass {tot:.4g} on {sum(1 for _ in cnt)} classes: '
              + ', '.join(f'{k:05x}:{v / tot:.3f}' for k, v in cnt.most_common(40)), flush=True)
        # (2026-12-15) the split between the 69, G's other classes and the classes outside G, and with
        # DUAL_CLASSES_OUT every class's share (JSON {hex: share})
        cat_ = {}
        for nm_, f_ in (('S69', 'S69_classes.json'), ('G134', 'G134_classes.json')):
            fp_ = os.path.join(ROOT, 'hpc/units/data', f_)
            if os.path.exists(fp_):
                cat_[nm_] = {int(c) for c in json.load(open(fp_))}
        if len(cat_) == 2:
            sh = {'S69': 0.0, 'G minus 69': 0.0, 'outside G': 0.0}
            for k, v in cnt.items():
                sh['S69' if k in cat_['S69'] else 'G minus 69' if k in cat_['G134'] else 'outside G'] += v / tot
            print('dual mass by set: ' + ', '.join(f'{k} {v:.4f}' for k, v in sh.items()), flush=True)
        if os.environ.get('DUAL_CLASSES_OUT'):
            json.dump({f'{k:05x}': v / tot for k, v in cnt.most_common()}, open(os.environ['DUAL_CLASSES_OUT'], 'w'))


if __name__ == '__main__':
    main()
