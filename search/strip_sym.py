"""Symmetry reduction of the eta = 0 strip LP (2026-12-10).

The product graph of a strip certificate (csrc/product_build.c: 3-row band read column by column, the
skeleton run on the top row pair (state k) and on the bottom row pair (state kk)) has two symmetries
when the window set is closed under them (window classes are orbits, so it is):

  s  generation swap: column letter d -> swap(d), pair letter g -> swap(g), k -> s(k), kk -> s(kk);
  v  vertical flip:   d -> vflip(d), g -> flip(g), and top and bottom pairs exchange: (k, kk) ->
     (v(kk), v(k)).  TOP(vflip d) = flip(BOT d), so the step weight
     D chi - phi(kk, BOT c) + phi(k, TOP c) is preserved if phi(v k, flip g) = -phi(k, g).

chi (middle cell alive in both generations: +1, dead in both: -1) is invariant under both.  The maps
on skeleton states are found by running the skeleton on transformed letters from the start state
(the skeleton is canonical, so the map is well defined; this is checked).  Averaging a feasible
(phi, psi, h) over the group {1, s, v, sv} gives a feasible point, and the analytic centre is
invariant, so the LP may be solved on symmetric points: h(tau u) = h(u), phi(s k, swap g) = phi(k, g),
phi(v k, flip g) = -phi(k, g) (likewise psi), one row per edge orbit.  Its tight set is the tight set
T of the full LP, because a symmetric relative-interior point is a relative-interior point."""
import os
import numpy as np
import scipy.sparse as sp


def swap_pair(g):
    return g if ALL_PERIODS else ((g & 3) << 2) | ((g >> 2) & 3)


def flip_pair(g):
    return ((g & 1) << 1) | ((g >> 1) & 1) | ((g & 4) << 1) | ((g >> 1) & 4)


# (2026-12-26) ALL_PERIODS=1: strips of pairs (x, F(x)) for every period; the exchange of the generations is no symmetry then, and is replaced by the identity everywhere
ALL_PERIODS = bool(int(os.environ.get('ALL_PERIODS', '0')))


def swap_col(d):
    return d if ALL_PERIODS else ((d & 7) << 3) | ((d >> 3) & 7)


def flip_col(d):
    b = lambda i: (d >> i) & 1   # noqa: E731
    return (b(2) | (b(1) << 1) | (b(0) << 2)) | ((b(5) | (b(4) << 1) | (b(3) << 2)) << 3)


def skeleton_map(T, perm):
    """sigma with sigma(T[k, g]) = T[sigma(k), perm[g]], sigma(0) = 0; ValueError if inconsistent."""
    K = T.shape[0]
    sig = np.full(K, -1, dtype=np.int64)
    sig[0] = 0
    queue = [0]
    for k in queue:
        sk = sig[k]
        for g in range(16):
            a, b = int(T[k, g]), int(T[sk, perm[g]])
            if a < 0 or b < 0:
                if (a < 0) != (b < 0):
                    raise ValueError('skeleton not symmetric (reject mismatch)')
                continue
            if sig[a] < 0:
                sig[a] = b
                queue.append(a)
            elif sig[a] != b:
                raise ValueError('skeleton map inconsistent')
    un = np.flatnonzero(sig < 0)          # the numbered reject state (a row of -1s) is not reached
    if (T[un] >= 0).any():
        raise ValueError('unreached live skeleton states')
    sig[un] = un
    return sig


def _vkey(t, a, b, k, kk):
    return (t.astype(np.int64) << 61) | (a.astype(np.int64) << 55) | (b.astype(np.int64) << 49) | \
        (k.astype(np.int64) << 24) | kk.astype(np.int64)


def vertex_maps(PA, sig_s, sig_v):
    """tau_s, tau_v on product vertices."""
    cs = np.array([swap_col(d) for d in range(64)])
    cf = np.array([flip_col(d) for d in range(64)])
    t, a, b, k, kk = PA.vtype, PA.va.astype(np.int64), PA.vb.astype(np.int64), PA.vk.astype(np.int64), PA.vkk.astype(np.int64)
    special = t <= 1                     # start, terminal: no letters, states 0
    key = _vkey(t, a, b, k, kk)
    order = np.argsort(key)
    sk_ = key[order]

    def find(img):
        pos = np.searchsorted(sk_, img)
        pos = np.minimum(pos, len(sk_) - 1)
        if not (sk_[pos] == img).all():
            raise ValueError('vertex image missing: the product graph is not symmetric')
        return order[pos]
    # type-2 vertices carry b = 0 (no second letter): keep it 0
    bs = np.where(t == 2, 0, cs[b])
    bf = np.where(t == 2, 0, cf[b])
    img_s = np.where(special, key, _vkey(t, cs[a], bs, sig_s[k], sig_s[kk]))
    img_v = np.where(special, key, _vkey(t, cf[a], bf, sig_v[kk], sig_v[k]))
    return find(img_s), find(img_v)


def reduce_lp(PA, T, keys_phi, keys_psi, o_h, o_phi, o_psi, nvar, rows_keep):
    """Returns (P, rep_rows): P (nvar x nred) sparse with x = P y on symmetric points, and the kept row
    indices (subset of rows_keep, one per edge orbit; the last row, m, is the C row and is kept)."""
    n, m = PA.nverts, PA.nedges
    sig_s = skeleton_map(T, [swap_pair(g) for g in range(16)])
    sig_v = skeleton_map(T, [flip_pair(g) for g in range(16)])
    ts, tv = vertex_maps(PA, sig_s, sig_v)
    tsv = ts[tv]
    # vertex orbits (h: invariant)
    hrep = np.minimum.reduce([np.arange(n), ts, tv, tsv])
    # phi keys (k, g): s -> (sig_s k, swap g) sign +; v -> (sig_v k, flip g) sign -
    gsw = np.array([swap_pair(g) for g in range(16)])
    gfl = np.array([flip_pair(g) for g in range(16)])

    def orbit_signed(keys, kfun_s, kfun_v):
        idx = lambda img: np.searchsorted(keys, img)   # noqa: E731
        js, jv = idx(kfun_s(keys)), idx(kfun_v(keys))
        for arr, img in ((js, kfun_s(keys)), (jv, kfun_v(keys))):
            if not (keys[np.minimum(arr, len(keys) - 1)] == img).all():
                raise ValueError('potential key image missing')
        jsv = js[jv]
        j0 = np.arange(len(keys))
        mem = np.stack([j0, js, jv, jsv])           # members, signs + + - -
        sgn = np.array([1, 1, -1, -1])[:, None]
        zero = np.zeros(len(keys), dtype=bool)
        for a_ in range(4):
            for b_ in range(a_ + 1, 4):
                zero |= (mem[a_] == mem[b_]) & (sgn[a_, 0] != sgn[b_, 0])
        rep = mem.min(axis=0)
        # sign of the rep in j's list: x_j = s_rep x_rep
        which = np.argmin(mem, axis=0)
        sign = sgn[which, 0]
        return rep, sign, zero
    kf_s = lambda kk: sig_s[kk // 16] * 16 + gsw[kk % 16]    # noqa: E731
    kf_v = lambda kk: sig_v[kk // 16] * 16 + gfl[kk % 16]    # noqa: E731
    prep, psign, pzero = orbit_signed(keys_phi, kf_s, kf_v)
    qrep, qsign, qzero = orbit_signed(keys_psi, lambda k: sig_s[k], lambda k: sig_v[k])
    # assemble P: columns: eta(0), C(1), h orbits, phi orbits, psi orbits
    hr_u, hr_inv = np.unique(hrep, return_inverse=True)
    pr_u, pr_inv = np.unique(prep[~pzero], return_inverse=True)
    qr_u, qr_inv = np.unique(qrep[~qzero], return_inverse=True)
    o_hr, o_pr = 2, 2 + len(hr_u)
    o_qr = o_pr + len(pr_u)
    nred = o_qr + len(qr_u)
    pj = np.flatnonzero(~pzero)
    qj = np.flatnonzero(~qzero)
    rows = np.concatenate([[0, 1], o_h + np.arange(n), o_phi + pj, o_psi + qj])
    cols = np.concatenate([[0, 1], o_hr + hr_inv, o_pr + pr_inv, o_qr + qr_inv])
    vals = np.concatenate([[1.0, 1.0], np.ones(n), psign[pj].astype(float), qsign[qj].astype(float)])
    P = sp.csr_matrix((vals, (rows, cols)), shape=(nvar, nred))
    # edge orbits, among the kept rows
    ek = PA.src.astype(np.int64) * n + PA.dst.astype(np.int64)
    order = np.argsort(ek)
    sk_ = ek[order]

    def efind(s_, d_):
        img = s_.astype(np.int64) * n + d_.astype(np.int64)
        pos = np.minimum(np.searchsorted(sk_, img), m - 1)
        if not (sk_[pos] == img).all():
            raise ValueError('edge image missing')
        return order[pos]
    es_ = efind(ts[PA.src], ts[PA.dst])
    ev_ = efind(tv[PA.src], tv[PA.dst])
    esv_ = efind(tsv[PA.src], tsv[PA.dst])
    erep = np.minimum.reduce([np.arange(m), es_, ev_, esv_])
    rk = np.asarray(rows_keep)
    edge_rows = rk[rk < m]
    rep_rows = np.unique(erep[edge_rows])
    rep_rows = np.concatenate([rep_rows, rk[rk >= m]])
    info = dict(nvar=nvar, nred=nred, rows=len(rk), rows_red=len(rep_rows),
                phi_zero=int(pzero.sum()), psi_zero=int(qzero.sum()),
                fixed_s=int((sig_s == np.arange(len(sig_s))).sum()), fixed_v=int((sig_v == np.arange(len(sig_v))).sum()))
    info['erep'] = erep
    return P, rep_rows, info
