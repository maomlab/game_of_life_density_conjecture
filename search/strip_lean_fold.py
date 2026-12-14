"""The SYM-folded strip LP without the full matrix ([WS] E.4, 2026-12-13).

search/strip_group_cert.py (SYM=1) builds the full constraint matrix A (one row per product edge, ~4
nonzeros each, int64/float64: ~6e9 nonzeros for the 165 at depth 4), slices the kept rows, and folds by
A[rep] @ P (search/strip_sym.py reduce_lp).  Unit 112 peaked at 728 GB of host memory, nearly all of it in
these copies; the folded LP itself has 2.0e9 nonzeros (~16 GB in int32/float32).  This module builds the
folded rows directly from the product arrays, in chunks:

  * edge orbits without sorting edge keys: the product is deterministic per letter and its edges are
    grouped by source in letter order (csrc/product_build.c), so the edge (s, c) has index
    off[s] + popcount(mask[s] & (2^c - 1)), with mask[s] the letters read out of s; the image of an edge
    under a symmetry tau is (tau s, tau c) (terminal edges: (tau s, terminal));
  * folded row of a representative edge e: the columns of A's row e mapped through P (h orbit, signed
    phi / psi orbit), duplicates merged, zero coefficients dropped;
  * P @ y, the columns read by the kept rows, and the slacks of all rows, from the product arrays.

The result is the same matrix as (A[rep] @ P) up to explicit zeros (checked by search/strip_lean_fold_test.py)."""
import numpy as np
import scipy.sparse as sp

import strip_sym

_PC16 = np.array([bin(i).count('1') for i in range(1 << 16)], dtype=np.uint8)
CH = 1 << 25


def _popcount(x):
    x = x.astype(np.uint64, copy=False)
    m16 = np.uint64(0xFFFF)
    return (_PC16[(x & m16).astype(np.int64)].astype(np.int64) + _PC16[((x >> np.uint64(16)) & m16).astype(np.int64)]
            + _PC16[((x >> np.uint64(32)) & m16).astype(np.int64)] + _PC16[(x >> np.uint64(48)).astype(np.int64)])


class EdgeIndex:
    """index of the edge (s, c) / of the terminal edge of s, for a product whose edges are grouped by
    source (non-decreasing src) and ordered by letter within a source, the terminal edge last"""

    def __init__(self, PA):
        n, m = PA.nverts, PA.nedges
        src = PA.src
        for i in range(0, m - 1, CH):
            if (np.diff(src[i:i + CH + 1].astype(np.int64)) < 0).any():
                raise ValueError('product edges are not grouped by source')
        self.off = np.searchsorted(src, np.arange(n + 1)).astype(np.int64)
        step = PA.kind == 0
        bits = np.where(step, np.left_shift(np.uint64(1), PA.c.astype(np.uint64)), np.uint64(0))
        cnt = np.diff(self.off)
        self.mask = np.zeros(n, dtype=np.uint64)
        nz = np.flatnonzero(cnt > 0)
        self.mask[nz] = np.add.reduceat(bits, self.off[nz]).astype(np.uint64)
        tp = np.full(n, -1, dtype=np.int64)
        te = np.flatnonzero(~step)
        tp[src[te]] = te
        self.term = tp

    def step_edge(self, s, c):
        s = s.astype(np.int64)
        c = c.astype(np.uint64)
        mk = self.mask[s]
        if ((mk >> c) & np.uint64(1) == 0).any():
            raise ValueError('edge image missing: the product graph is not symmetric')
        below = mk & ((np.uint64(1) << c) - np.uint64(1))
        return self.off[s] + _popcount(below)

    def edge(self, s, c, kind):
        out = np.empty(len(s), dtype=np.int64)
        st = kind == 0
        out[st] = self.step_edge(s[st], c[st])
        t_ = self.term[s[~st].astype(np.int64)]
        if (t_ < 0).any():
            raise ValueError('terminal edge image missing')
        out[~st] = t_
        return out


def fold(PA, T, keys_phi, keys_psi, o_h, o_phi, o_psi, nvar, keep, rhs_edge, log=print):
    """keep: bool (m,) rows kept (the C row m is always kept, last); rhs_edge: callable(e) -> rhs of edges e.
    Returns (A_r csr, b_r, maps): maps for expand() / used_columns()."""
    n, m = PA.nverts, PA.nedges
    sig_s = strip_sym.skeleton_map(T, [strip_sym.swap_pair(g) for g in range(16)])
    sig_v = strip_sym.skeleton_map(T, [strip_sym.flip_pair(g) for g in range(16)])
    ts, tv = strip_sym.vertex_maps(PA, sig_s, sig_v)
    tsv = ts[tv]
    hrep = np.minimum.reduce([np.arange(n), ts, tv, tsv])
    gsw = np.array([strip_sym.swap_pair(g) for g in range(16)])
    gfl = np.array([strip_sym.flip_pair(g) for g in range(16)])

    def orbit_signed(keys, kfun_s, kfun_v):
        idx = lambda img: np.searchsorted(keys, img)   # noqa: E731
        js, jv = idx(kfun_s(keys)), idx(kfun_v(keys))
        for arr, img in ((js, kfun_s(keys)), (jv, kfun_v(keys))):
            if not (keys[np.minimum(arr, len(keys) - 1)] == img).all():
                raise ValueError('potential key image missing')
        jsv = js[jv]
        mem = np.stack([np.arange(len(keys)), js, jv, jsv])
        sgn = np.array([1, 1, -1, -1])
        zero = np.zeros(len(keys), dtype=bool)
        for a_ in range(4):
            for b_ in range(a_ + 1, 4):
                zero |= (mem[a_] == mem[b_]) & (sgn[a_] != sgn[b_])
        return mem.min(axis=0), sgn[np.argmin(mem, axis=0)], zero
    kf_s = lambda kk: sig_s[kk // 16] * 16 + gsw[kk % 16]    # noqa: E731
    kf_v = lambda kk: sig_v[kk // 16] * 16 + gfl[kk % 16]    # noqa: E731
    prep, psign, pzero = orbit_signed(keys_phi, kf_s, kf_v)
    qrep, qsign, qzero = orbit_signed(keys_psi, lambda k: sig_s[k], lambda k: sig_v[k])
    hr_u, hr_inv = np.unique(hrep, return_inverse=True)
    pr_u, pr_inv = np.unique(prep[~pzero], return_inverse=True)
    qr_u, qr_inv = np.unique(qrep[~qzero], return_inverse=True)
    o_hr, o_pr = 2, 2 + len(hr_u)
    o_qr = o_pr + len(pr_u)
    nred = o_qr + len(qr_u)
    hcol = (o_hr + hr_inv).astype(np.int64)
    pcol = np.full(len(keys_phi), -1, dtype=np.int64)
    pcol[~pzero] = o_pr + pr_inv
    qcol = np.full(len(keys_psi), -1, dtype=np.int64)
    qcol[~qzero] = o_qr + qr_inv
    psg, qsg = psign.astype(np.float64), qsign.astype(np.float64)
    del hrep, prep, qrep, hr_inv, pr_inv, qr_inv
    # edge orbits, chunked: rep_mask[min of the orbit of every kept edge] = True (as reduce_lp: unique(erep[kept]))
    EI = EdgeIndex(PA)
    cs = np.array([strip_sym.swap_col(d) for d in range(64)], dtype=np.int64)
    cf = np.array([strip_sym.flip_col(d) for d in range(64)], dtype=np.int64)
    rep_mask = np.zeros(m, dtype=bool)
    for i in range(0, m, CH):
        e = np.arange(i, min(m, i + CH), dtype=np.int64)
        e = e[keep[e]]
        if not len(e):
            continue
        s_, c_, kd = PA.src[e].astype(np.int64), PA.c[e].astype(np.int64), PA.kind[e]
        er = np.minimum(e, EI.edge(ts[s_], cs[c_], kd))
        er = np.minimum(er, EI.edge(tv[s_], cf[c_], kd))
        er = np.minimum(er, EI.edge(tsv[s_], cs[cf[c_]], kd))
        rep_mask[er] = True
    del EI
    rep = np.flatnonzero(rep_mask)
    del rep_mask
    log(f'  LEAN_FOLD: {len(rep)} folded edge rows of {int(keep.sum())} kept, {nred} columns')
    TOP, BOT = np.array([strip_sym_top(d) for d in range(64)]), np.array([strip_sym_bot(d) for d in range(64)])
    pk = lambda a, g: np.searchsorted(keys_phi, a.astype(np.int64) * 16 + g)   # noqa: E731
    qk = lambda a: np.searchsorted(keys_psi, a.astype(np.int64))              # noqa: E731
    # assemble: 4 entries per row, merged per row
    R = len(rep) + 1
    counts = np.zeros(R, dtype=np.int64)
    cols_parts, vals_parts = [], []
    for i in range(0, len(rep), CH):
        e = rep[i:i + CH]
        st = PA.kind[e] == 0
        C4 = np.empty((len(e), 4), dtype=np.int64)
        V4 = np.empty((len(e), 4), dtype=np.float64)
        C4[:, 0], V4[:, 0] = hcol[PA.dst[e]], 1.0
        C4[:, 1], V4[:, 1] = hcol[PA.src[e]], -1.0
        c_ = PA.c[e].astype(np.int64)
        jb = np.where(st, pk(PA.kk[e], BOT[c_]), 0)
        jt = np.where(st, pk(PA.k[e], TOP[c_]), 0)
        qb, qt = np.where(st, 0, qk(PA.kk[e])), np.where(st, 0, qk(PA.k[e]))
        C4[:, 2] = np.where(st, pcol[jb], qcol[qb])
        V4[:, 2] = -np.where(st, psg[jb], qsg[qb])
        C4[:, 3] = np.where(st, pcol[jt], qcol[qt])
        V4[:, 3] = np.where(st, psg[jt], qsg[qt])
        V4[C4 < 0] = 0.0                       # zero orbits (phi forced to 0)
        C4[C4 < 0] = 0
        o = np.argsort(C4, axis=1, kind='stable')
        C4 = np.take_along_axis(C4, o, 1)
        V4 = np.take_along_axis(V4, o, 1)
        for j in (3, 2, 1):                    # merge equal neighbours into the leftmost
            same = C4[:, j] == C4[:, j - 1]
            V4[same, j - 1] += V4[same, j]
            V4[same, j] = 0.0
        nzm = V4 != 0.0
        counts[i:i + len(e)] = nzm.sum(axis=1)
        cols_parts.append(C4[nzm].astype(np.int32 if nred < 2 ** 31 else np.int64))
        vals_parts.append(V4[nzm].astype(np.float32))
    # the C row: -h(terminal) - C
    ct = sorted({int(hcol[1]): -1.0, 1: -1.0}.items()) if hcol[1] != 1 else [(1, -2.0)]
    cols_parts.append(np.array([c for c, _ in ct], dtype=cols_parts[0].dtype if cols_parts else np.int32))
    vals_parts.append(np.array([v for _, v in ct], dtype=np.float32))
    counts[-1] = len(ct)
    indptr = np.zeros(R + 1, dtype=np.int64)
    np.cumsum(counts, out=indptr[1:])
    indices = np.concatenate(cols_parts)
    data = np.concatenate(vals_parts)
    del cols_parts, vals_parts
    if indptr[-1] < 2 ** 31 and indices.dtype == np.int32:
        indptr = indptr.astype(np.int32)
    A_r = sp.csr_matrix((data, indices, indptr), shape=(R, nred))
    b_r = np.concatenate([rhs_edge(rep), [0.0]])
    maps = dict(hcol=hcol, pcol=pcol, qcol=qcol, psg=psg, qsg=qsg, nred=nred, o_h=o_h, o_phi=o_phi, o_psi=o_psi,
                nvar=nvar, rep=rep, info=dict(nvar=nvar, nred=nred, rows=int(keep.sum()) + 1, rows_red=R,
                                              phi_zero=int(pzero.sum()), psi_zero=int(qzero.sum())))
    return A_r, b_r, maps


def strip_sym_top(d):
    r = 0
    for rr in (-1, 0):
        for t in (0, 1):
            if (d >> ((rr + 1) + 3 * t)) & 1:
                r |= 1 << ((rr + 1) + 2 * t)
    return r


def strip_sym_bot(d):
    r = 0
    for rr in (0, 1):
        for t in (0, 1):
            if (d >> ((rr + 1) + 3 * t)) & 1:
                r |= 1 << (rr + 2 * t)
    return r


def expand(maps, y):
    """x = P y"""
    x = np.zeros(maps['nvar'])
    x[0], x[1] = y[0], y[1]
    o_h, o_phi, o_psi = maps['o_h'], maps['o_phi'], maps['o_psi']
    x[o_h:o_h + len(maps['hcol'])] = y[maps['hcol']]
    p, q = maps['pcol'], maps['qcol']
    x[o_phi:o_phi + len(p)] = np.where(p >= 0, maps['psg'] * y[np.maximum(p, 0)], 0.0)
    x[o_psi:o_psi + len(q)] = np.where(q >= 0, maps['qsg'] * y[np.maximum(q, 0)], 0.0)
    return x


def used_columns(PA, keys_phi, keys_psi, o_h, o_phi, o_psi, nvar, keep):
    """the columns of A read by the kept rows (and the C row)"""
    used = np.zeros(nvar, dtype=bool)
    used[[1, o_h + 1]] = True
    for i in range(0, PA.nedges, CH):
        e = np.arange(i, min(PA.nedges, i + CH))
        e = e[keep[e]]
        used[o_h + PA.src[e]] = True
        used[o_h + PA.dst[e]] = True
        st = PA.kind[e] == 0
        es_ = e[st]
        c_ = PA.c[es_].astype(np.int64)
        TOP = np.array([strip_sym_top(d) for d in range(64)])
        BOT = np.array([strip_sym_bot(d) for d in range(64)])
        used[o_phi + np.searchsorted(keys_phi, PA.kk[es_].astype(np.int64) * 16 + BOT[c_])] = True
        used[o_phi + np.searchsorted(keys_phi, PA.k[es_].astype(np.int64) * 16 + TOP[c_])] = True
        et_ = e[~st]
        used[o_psi + np.searchsorted(keys_psi, PA.kk[et_].astype(np.int64))] = True
        used[o_psi + np.searchsorted(keys_psi, PA.k[et_].astype(np.int64))] = True
    return used


def edge_slacks(PA, x, keys_phi, keys_psi, o_h, o_phi, o_psi, rhs_edge):
    """rhs - A x on every edge row (as rhs[:m] - (A @ x)[:m])"""
    TOP = np.array([strip_sym_top(d) for d in range(64)])
    BOT = np.array([strip_sym_bot(d) for d in range(64)])
    out = np.empty(PA.nedges)
    for i in range(0, PA.nedges, CH):
        e = np.arange(i, min(PA.nedges, i + CH))
        st = PA.kind[e] == 0
        c_ = PA.c[e].astype(np.int64)
        lhs = x[o_h + PA.dst[e]] - x[o_h + PA.src[e]]
        jb = np.searchsorted(keys_phi, PA.kk[e].astype(np.int64) * 16 + BOT[c_])
        jt = np.searchsorted(keys_phi, PA.k[e].astype(np.int64) * 16 + TOP[c_])
        qb = np.searchsorted(keys_psi, PA.kk[e].astype(np.int64))
        qt = np.searchsorted(keys_psi, PA.k[e].astype(np.int64))
        jb, jt = np.minimum(jb, len(keys_phi) - 1), np.minimum(jt, len(keys_phi) - 1)
        qb, qt = np.minimum(qb, len(keys_psi) - 1), np.minimum(qt, len(keys_psi) - 1)
        lhs += np.where(st, -x[o_phi + jb] + x[o_phi + jt], -x[o_psi + qb] + x[o_psi + qt])
        out[i:i + len(e)] = rhs_edge(e) - lhs
    return out
