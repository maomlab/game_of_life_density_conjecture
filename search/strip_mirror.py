"""Mirror coupling: the law of row-pair words is invariant under left-right reflection  (2026-12-25)

Averaged with its mirror image, a period-2 pattern reads every row-pair word as often as the reversed word.  So any function r of
words w of m letters may be added to a strip potential as r(w) - r(reversed w): its sum over a pattern and its mirror image is 0.
The window coupling contains this for words of 3 columns; the duals of the strip LPs violate it from 4 columns on.

The term costs no rows where the automaton determines the word: psi(state, letter) = sum over m of [r(w) - r(rev w)], w the last m letters.
A word is used if on every (state, letter) that the rows read it is certain whether the last letters are w, and the same for its images.
r is taken invariant under generation swap and vertical flip (the flip-odd part is phi's already) and odd under reversal.
"""
import numpy as np


def known_suffix(tab, live, L):
    """[K, L]: the last letters read on every path into the state, most recent first; -1 where the paths differ (and after it)."""
    K, nl = tab.shape
    k, g = np.nonzero(live & (tab >= 0))
    t = tab[k, g]
    s = np.full((K, L), -1, dtype=np.int8)
    for _ in range(L):                                     # after n steps: what n letters of memory give; never too much
        c = np.concatenate([g[:, None].astype(np.int8), s[k, :L - 1]], axis=1)
        lo, hi = np.full((K, L), 127, dtype=np.int8), np.full((K, L), -1, dtype=np.int8)
        for i in range(L):
            np.minimum.at(lo[:, i], t, c[:, i])
            np.maximum.at(hi[:, i], t, c[:, i])
        n = np.where(lo == hi, lo, -1)
        n[0] = -1                                          # the start state: nothing is known
        bad = np.cumsum(n < 0, axis=1) > 0
        n[bad] = -1
        if (n == s).all():
            break
        s = n
    return s


def histories(tab, live, steps):
    """All pairs (state, last n letters) that occur after n letters, for n = 1..steps: a list of (states, codes), code = sum letter 16^age."""
    K, nl = tab.shape
    kk, gg = np.nonzero(live & (tab >= 0))
    first = np.searchsorted(kk, np.arange(K + 1))
    k, code, out = np.arange(K), np.zeros(K, dtype=np.int64), []
    for n in range(steps):
        d = first[k + 1] - first[k]
        at = np.repeat(first[k] - np.concatenate([[0], np.cumsum(d)[:-1]]), d) + np.arange(d.sum())
        g = gg[at]
        u = np.unique(tab[kk[at], g].astype(np.int64) * nl ** (n + 1) + np.repeat(code, d) * nl + g)     # 25 + 4 (n + 1) bits
        k, code = u // nl ** (n + 1), u % nl ** (n + 1)
        out.append((k, code))
    return out


def mirror_space(tab, used, M, gs, gf):
    """Words of 4..M letters.  Returns (entry, variable, sign, number of variables, info) of psi = R rho on the K nl entries (state, letter).

    A word (v, g) is used if every state that some path reading v leads to has v as its only possible past, and the same for its images."""
    K, nl = tab.shape
    assert nl == 16 and 4 <= M <= 10
    live = used.reshape(K, nl) & (tab >= 0)
    pw = 16 ** np.arange(M, dtype=np.int64)

    def per(x, m, f):                                      # f on every letter
        return sum(f[(x // pw[i]) % 16] * pw[i] for i in range(m))

    def rev(x, m):
        return sum(((x // pw[i]) % 16) * pw[m - 1 - i] for i in range(m))
    E, J, Z, nv, info = [], [], [], 0, []
    gs, gf = np.asarray(gs, dtype=np.int64), np.asarray(gf, dtype=np.int64)
    for m, (k, v) in enumerate(histories(tab, live, M - 1), 2):       # pasts of m - 1 letters
        if m < 4:
            continue
        one = np.bincount(k, minlength=K)[k] == 1
        a, g = np.nonzero(live[k])                         # all (past, letter) that occur, with their entry
        x, e, sure = v[a] * 16 + g, k[a] * nl + g, one[a]  # least significant letter = most recent
        w, inv = np.unique(x, return_inverse=True)
        bad = np.bincount(inv, ~sure, len(w)) > 0
        bw = w[bad]
        im = []
        for f in (None, gs, gf, gs[gf]):
            y = w if f is None else per(w, m, f)
            im += [y, rev(y, m)]
        ok = np.ones(len(w), dtype=bool)
        if len(bw):
            for y in im:
                i = np.minimum(np.searchsorted(bw, y), len(bw) - 1)
                ok &= bw[i] != y
        im = np.stack(im)
        p, q = im[0::2].min(axis=0), im[1::2].min(axis=0)   # least member of the even and of the odd images
        ok &= p != q                                       # a word whose reversal is an image of it is no constraint
        u, j = np.unique(np.minimum(p, q)[ok], return_inverse=True)
        var = np.full(len(w), -1, dtype=np.int64)
        var[ok] = j
        z = var[inv] >= 0
        E.append(e[z])
        J.append(nv + var[inv[z]])
        Z.append(np.where(p[inv[z]] < q[inv[z]], 1.0, -1.0))
        info.append((m, len(w), int(ok.sum()), len(u)))
        nv += len(u)
    return np.concatenate(E), np.concatenate(J), np.concatenate(Z), nv, info


def with_letters(tab, n, most=None):
    """The automaton times the memory of the last n letters.  For n <= 2 the vertices of the product graph know them already: no new rows.

    most [K] (selective letters, 2026-12-25): state k remembers at most most[k] <= n of them.  On a step into k the older ones are forgotten, so what is
    remembered is a function of the letters read and the automaton stays deterministic, over the old one, and rejects the same words, whatever `most` is."""
    K, nl = tab.shape
    cut = (nl + 1) ** np.minimum(np.full(K, n) if most is None else np.asarray(most, dtype=np.int64), n)
    mod = (nl + 1) ** n                                    # letter + 1 per place, 0: not read yet
    num, keys, front, rows = {}, [0], [0], []
    code = np.array([0], dtype=np.int64)                   # state * mod + letters
    seen = code
    out = []
    while len(code):
        k, l = code // mod, code % mod
        t = tab[k]
        nx = np.where(t >= 0, t.astype(np.int64) * mod + (l[:, None] * (nl + 1) + np.arange(nl) + 1) % cut[np.maximum(t, 0)], -1)
        out.append((code, nx))
        u = np.unique(nx)
        u = u[u >= 0]
        code = np.setdiff1d(u, seen, assume_unique=True)
        seen = np.union1d(seen, code)
    c = np.concatenate([a for a, _ in out])
    nx = np.concatenate([b for _, b in out])
    o = np.argsort(c)
    assert c[0] == 0
    pos = np.empty(len(c), dtype=np.int64)
    pos[o] = np.arange(len(c))
    cs, nx = c[o], nx[o]                                    # state 0 (nothing read) stays first
    T = np.where(nx >= 0, np.searchsorted(cs, np.maximum(nx, 0)), -1)
    return T, cs // mod


def strip_words(key, deg, c, kof, tab, used, n, top, bot_up, cs, cf):
    """Mirror coupling of whole strips: per row (edge orbit) the variable and sign of r(w) - r(rev w), w the last n columns of three cells.

    The vertex knows the last two columns, the edge the new one, and older columns come from what both states know.  Rows whose states know
    fewer than n - 1 letters, and words that an unknown row could end with, are left out.  Returns (variable or -1, sign, number, info)."""
    nl = 16
    K = tab.shape[0]
    s = known_suffix(tab, used.reshape(K, nl) & (tab >= 0), n - 1).astype(np.int64)
    inv = np.full(nl * nl, -1, dtype=np.int64)
    inv[np.asarray(top) * nl + np.asarray(bot_up)] = np.arange(64)
    M = np.uint64(0x1FFFFFF)
    a, b = (key >> np.uint64(56)).astype(np.int64), ((key >> np.uint64(50)) & np.uint64(63)).astype(np.int64)
    k, kk = kof[((key >> np.uint64(25)) & M).astype(np.int64)], kof[(key & M).astype(np.int64)]
    v, ln = b * 64 + a * 64 ** 2, np.full(len(key), 2)      # least significant column = most recent
    for i in range(2, n - 1):                              # column i + 1 back, seen by both states
        t, u = s[k, i], s[kk, i]
        d = np.where((t >= 0) & (u >= 0), inv[np.maximum(t, 0) * nl + np.maximum(u, 0)], -1)
        assert (d[(t >= 0) & (u >= 0)] >= 0).all(), 'the two states disagree on the middle row'
        more = (d >= 0) & (ln == i)
        v += np.where(more, d, 0) * 64 ** (i + 1)
        ln += more
    deg = deg.astype(np.int64)
    pw = 64 ** np.arange(n, dtype=np.int64)
    cs, cf = np.asarray(cs, dtype=np.int64), np.asarray(cf, dtype=np.int64)
    maps = (np.arange(64), cs, cf, cs[cf])

    def image(w, m, f, r):
        return sum(f[(w // pw[i]) % 64] * pw[m - 1 - i if r else i] for i in range(m))
    # blocks of keys, and tables over all words instead of sorting: a solve may have 10^9 rows
    start = np.concatenate([[0], np.cumsum(deg)])
    cut = np.unique(np.concatenate([np.arange(0, len(key), 1 << 22), [len(key)]]))
    blocks = [(slice(a, b), slice(start[a], start[b])) for a, b in zip(cut[:-1], cut[1:])]
    seen = [None if m < 3 else np.zeros(64 ** m, dtype=bool) for m in range(n + 1)]
    for q, e in blocks:
        x, lx = np.repeat(v[q], deg[q]) + c[e], np.repeat(ln[q], deg[q]) + 1
        for m in range(3, n + 1):
            seen[m][x[lx == m]] = True
    w = np.flatnonzero(seen[n])
    ev = np.stack([image(w, n, f, False) for f in maps])
    od = np.stack([image(w, n, f, True) for f in maps])
    ok = np.ones(len(w), dtype=bool)
    for m in range(3, n):                                  # a row that knows only m columns: every word that ends like it is out
        y = np.flatnonzero(seen[m])
        if len(y):
            out = np.zeros(64 ** m, dtype=bool)
            for f in maps:
                out[image(y, m, f, False)] = True
            for z in (*ev, *od):
                ok &= ~out[z % 64 ** m]
    p, q = ev.min(axis=0), od.min(axis=0)
    ok &= p != q
    u, j = np.unique(np.minimum(p, q)[ok], return_inverse=True)
    var, sgn = np.full(64 ** n, -1, dtype=np.int32), np.zeros(64 ** n, dtype=np.int8)
    var[w[ok]] = j
    sgn[w[ok]] = np.where(p < q, 1, -1)[ok]
    V, Z = np.empty(len(c), dtype=np.int32), np.empty(len(c), dtype=np.int8)
    for q, e in blocks:
        x, lx = np.repeat(v[q], deg[q]) + c[e], np.repeat(ln[q], deg[q]) + 1
        full = lx == n
        V[e], Z[e] = np.where(full, var[np.where(full, x, 0)], -1), np.where(full, sgn[np.where(full, x, 0)], 0)
    return V, Z, len(u), (len(w), int(ok.sum()), float((V >= 0).mean()))


if __name__ == '__main__':                                 # usage: strip_mirror.py TABLE.npz N OUT.npz: the table times the last N letters, for SKEL_TABLE=
    import sys
    T_ = np.load(sys.argv[1])['tab'].astype(np.int64)
    new_, old_ = with_letters(T_, int(sys.argv[2]))
    np.savez_compressed(sys.argv[3], tab=new_.astype(np.int32), old=old_.astype(np.int32))
    print(f'LETTERS {sys.argv[2]}: {len(T_)} -> {len(new_)} states')
