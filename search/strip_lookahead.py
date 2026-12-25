"""The look-ahead counter ([SG def:lookahead, prop:relational], N.2; 2026-12-24).

The cascade with memory (RECENCY=L:J:label) knows how long ago its run was last restarted.  The look-ahead counter
also tells the potentials how many columns remain until the next restart, capped at M.  That is a relational skeleton:
state (k, m), m in 0..M; reading g from k,

    a restart (the counter of the cascade returns to 0):  m = 0, and the next m' is free;
    no restart:                                           m >= 1 -> m' = m - 1, or m = M -> m' = M.

Every row-pair word has a run (m = the true distance to the next restart, capped, infinite past the end of the word),
so a certificate on the lifted product, with potentials phi(k, m, m', g) used for the top and the bottom row pair
alike, is sound: evaluate it on those runs.

lift_mirror: the same with a whole automaton that reads the row pair from right to left (MIRROR=d: the cascade of depth
d; the window set is closed under the left-right flip and a row-pair letter is one column, so the same table serves).
State (k, r) before reading g, r the state of the mirrored run on the letters from g onwards: r = T[r', g].  Every word
has exactly one such run, so potentials phi(k, r', g) are sound as before.

LOOKAHEAD=M in strip_coupled_eta.py (needs RECENCY; RECENCY=1:1:none is the plain cascade with the flag).  SYM=1 works:
the generation swap keeps the counters and the vertical flip exchanges the two of a vertex (sym_maps).
"""
import numpy as np

from gol_density import strips as S


def restart_flags(sk, layers):
    """R[k, g]: reading g from state k of the skeleton restarts the run.  ``layers``: the skeletons from the cascade
    with memory (states (run, counter, label)) outwards, each a product whose first part is the previous one."""
    tab = S.skeleton_table(sk)
    idx = np.arange(tab.shape[0])
    dead = np.zeros(tab.shape[0], dtype=bool)
    for lay in layers[:0:-1]:
        st = [lay.states[i] if not d else S.DEAD for i, d in zip(idx, dead)]
        dead |= np.array([s == S.DEAD for s in st])
        idx = np.array([0 if s == S.DEAD else int(s[0]) for s in st])
    c = np.array([-1 if d or layers[0].states[i] == S.DEAD else int(layers[0].states[i][1]) for i, d in zip(idx, dead)])
    return (tab >= 0) & (c[np.maximum(tab, 0)] == 0)


def lift(PA, R, M, e=None):
    """The product arrays with a look-ahead counter for each of the two runs; only edges on cycles of PA are lifted
    (or the edges e, e.g. those left by strip_coupled_eta.partner_filter)."""
    import scipy.sparse as sp
    from scipy.sparse.csgraph import connected_components
    TOP, BOT = S._topbot()
    n = PA.nverts
    if e is None:
        _, lab = connected_components(sp.csr_matrix((np.ones(PA.nedges, np.int8), (PA.src, PA.dst)), shape=(n, n)),
                                      directed=True, connection='strong')
        sz = np.bincount(lab)
        e = np.flatnonzero((lab[PA.src] == lab[PA.dst]) & ((sz[lab[PA.src]] > 1) | (PA.src == PA.dst)))
        del lab
    src, dst = PA.src[e].astype(np.int64), PA.dst[e].astype(np.int64)
    rt, rb = R[PA.k[e], TOP[PA.c[e]]], R[PA.kk[e], BOT[PA.c[e]]]
    B = M + 1

    def moves(r):
        return [(0, q, r) for q in range(B)] + [(m, m - 1, ~r) for m in range(1, B)] + [(M, M, ~r)]
    out = []
    for m, q, a in moves(rt):
        for p, u, b in moves(rb):
            i = np.flatnonzero(a & b)
            if len(i):
                out.append((i, (src[i] * B + m) * B + p, (dst[i] * B + q) * B + u,
                            (PA.k[e[i]].astype(np.int64) * B + m) * B + q, (PA.kk[e[i]].astype(np.int64) * B + p) * B + u))
    i, s2, d2, k2, kk2 = (np.concatenate([o[j] for o in out]) for j in range(5))
    del out
    small = np.int32 if PA.K * B * B < 2 ** 31 else np.int64
    k2, kk2 = k2.astype(small), kk2.astype(small)
    q2 = (d2 % (B * B)).astype(np.int16)                 # the counters after the letter
    vs = np.unique(np.concatenate([np.unique(s2), np.unique(d2)]))
    s2 = np.searchsorted(vs, s2).astype(np.int32)
    d2 = np.searchsorted(vs, d2).astype(np.int32)
    v = vs // (B * B)
    ei = e[i]
    Q = S.ProductArrays(len(vs), s2, d2, PA.kind[ei], k2, kk2, PA.c[ei], PA.chi[ei], PA.vtype[v], PA.va[v], PA.vb[v],
                        PA.vk[v], PA.vkk[v], PA.K * B * B)
    Q.lifted = dict(B=B, vs=vs, q=q2, base=PA, kid=B * B)
    return Q


def lift_mirror(PA, T):
    """The product arrays with a right-to-left run of the total table T on each of the two row pairs."""
    import scipy.sparse as sp
    from scipy.sparse.csgraph import connected_components
    TOP, BOT = S._topbot()
    n, B = PA.nverts, T.shape[0]
    T = T.astype(np.int64)
    _, lab = connected_components(sp.csr_matrix((np.ones(PA.nedges, np.int8), (PA.src, PA.dst)), shape=(n, n)),
                                  directed=True, connection='strong')
    sz = np.bincount(lab)
    e = np.flatnonzero((lab[PA.src] == lab[PA.dst]) & ((sz[lab[PA.src]] > 1) | (PA.src == PA.dst)))
    e = e[np.argsort(PA.dst[e], kind='stable')]          # grouped by target: backward expansion
    src, dst, c = PA.src[e].astype(np.int64), PA.dst[e].astype(np.int64), PA.c[e]
    gt, gb = TOP[c], BOT[c]
    off = np.searchsorted(dst, np.arange(n + 1))
    front = np.unique(dst) * (B * B)                     # every strip may end anywhere: mirrored runs start at 0
    seen = front
    es, ed, ei = [], [], []
    while len(front):
        v = front // (B * B)
        cnt = off[v + 1] - off[v]
        j = np.repeat(np.arange(len(front)), cnt)
        i = np.arange(cnt.sum()) - np.repeat(np.cumsum(cnt) - cnt, cnt) + np.repeat(off[v], cnt)
        rt, rb = front[j] // B % B, front[j] % B
        s_ = (src[i] * B + T[rt, gt[i]]) * B + T[rb, gb[i]]
        es.append(s_)
        ed.append(front[j])
        ei.append(i)
        front = np.setdiff1d(np.unique(s_), seen, assume_unique=True)
        seen = np.union1d(seen, front)
    s2, d2, i = np.concatenate(es), np.concatenate(ed), np.concatenate(ei)
    vs = seen
    ei = e[i]
    rt, rb = d2 // B % B, d2 % B
    v = vs // (B * B)
    Q = S.ProductArrays(len(vs), np.searchsorted(vs, s2).astype(np.int32), np.searchsorted(vs, d2).astype(np.int32),
                        PA.kind[ei], PA.k[ei].astype(np.int64) * B + rt, PA.kk[ei].astype(np.int64) * B + rb, PA.c[ei],
                        PA.chi[ei], PA.vtype[v], PA.va[v], PA.vb[v], PA.vk[v], PA.vkk[v], PA.K * B)
    Q.lifted = dict(B=B, vs=vs, q=rt * B + rb, base=PA, kid=B, mirror=T)
    return Q


def sym_maps(Q, sig_s, sig_v):
    """The symmetries of the lifted product: (sig_s, sig_v) on lifted skeleton numbers, (tau_s, tau_v) on vertices."""
    import strip_sym as SY
    B, vs = Q.lifted['B'], Q.lifted['vs']
    ts0, tv0 = SY.vertex_maps(Q.lifted['base'], sig_s, sig_v)
    v, m, p = vs // (B * B), vs // B % B, vs % B
    cs = cv = np.arange(B)                               # what the symmetries do to the counters: nothing
    if 'mirror' in Q.lifted:                             # and to the mirrored states
        cs = SY.skeleton_map(Q.lifted['mirror'], [SY.swap_pair(g) for g in range(16)])
        cv = SY.skeleton_map(Q.lifted['mirror'], [SY.flip_pair(g) for g in range(16)])
    Q.lifted['cs'], Q.lifted['cv'] = cs, cv

    def find(img):
        pos = np.minimum(np.searchsorted(vs, img), len(vs) - 1)
        assert (vs[pos] == img).all(), 'the lifted product is not symmetric'
        return pos
    ts, tv = find((ts0[v] * B + cs[m]) * B + cs[p]), find((tv0[v] * B + cv[p]) * B + cv[m])
    N = Q.lifted['kid']                                  # skeleton numbers: k * N + (counters, or mirrored state)
    rs, rv = (cs, cv) if N == B else (np.arange(N), np.arange(N))
    ls = (np.asarray(sig_s)[:, None] * N + rs).ravel()
    lv = (np.asarray(sig_v)[:, None] * N + rv).ravel()
    return ls, lv, ts, tv
