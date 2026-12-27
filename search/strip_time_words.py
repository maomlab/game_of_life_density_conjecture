"""The coupling in time on wider blocks (ALL_PERIODS=1 TIME_WIDTH=w, 2026-12-26).

psi(3 x 3 block of x) - psi(the same block of F(x)) makes the dual's x and F(x) agree on 3 columns only: on 3 x 4 blocks they differed by 6 %, on 3 x 5 by 13 % (total variation, allS round 13,
eta 0.0112).  For period 2 the generation swap makes them agree on words of every length.  Any function Theta of a 3 x w block of the strip telescopes over the generations in the same way,
and Theta(last w columns of x) - Theta(those of F(x)) is a function of the edge if its states know the last w - 1 letters.  No new rows, 8^w / 2 columns (Theta is even under the vertical flip,
as the folded graph needs).

Strip letters: bit rr + 1 + 3 t = the cell in row rr = -1, 0, 1 at generation t; letters of a row pair: bit 0 outer, bit 1 inner row, + 2 for the next generation.  Codes of blocks: base 8, the oldest column first."""
import numpy as np


def last_letters(tab, n):
    """The last n letters of every state (16: before the start), checked on every step of the table."""
    K = len(tab)
    val = np.full((K, n), -1, dtype=np.int64)
    val[0], todo = 16, np.array([0])
    while len(todo):
        t = tab[todo]
        k, g = np.nonzero(t >= 0)
        new, i = np.unique(t[k, g], return_index=True)
        fresh = val[new, 0] < 0
        new, i = new[fresh], i[fresh]
        val[new] = np.hstack([val[todo[k[i]], 1:], g[i][:, None]])
        todo = new
    assert (val >= 0).all(), 'states that are not reached'
    k, g = np.nonzero(tab >= 0)
    assert np.array_equal(val[tab[k, g]], np.hstack([val[k, 1:], g[:, None]])), f'the table does not determine the last {n} letters'
    return val


def flip(code, w):
    """The code of a 3 x w block turned upside down."""
    out = np.zeros_like(code)
    for j in range(w):
        c = (code >> (3 * j)) & 7
        out |= (((c & 1) << 2) | (c & 2) | (c >> 2)) << (3 * j)
    return out


def history(tab, key, w):
    """(code of the last w - 1 columns of x, of F(x)) per vertex; 8^(w - 1) for vertices too close to the start."""
    key = np.asarray(key).astype(np.uint64)
    v = last_letters(np.asarray(tab).astype(np.int64), w - 1)
    k, q = (((key >> np.uint64(s)) & np.uint64(0x1FFFFFF)).astype(np.int64) for s in (25, 0))
    top, bot = v[k], v[q]
    ok = (top < 16).all(axis=1) & (bot < 16).all(axis=1)
    out = []
    for s in (0, 2):
        a, b = (top >> s) & 3, (bot >> s) & 3
        assert np.array_equal((a >> 1)[ok], (b >> 1)[ok]), 'the two row pairs disagree on the middle row'
        c = a | ((b & 1) << 2)
        out.append(np.where(ok, sum(c[:, j] << (3 * (w - 2 - j)) for j in range(w - 1)), 1 << (3 * (w - 1))))
    # the last two columns are in the key as well
    ab = [(key >> np.uint64(56)).astype(np.int64), ((key >> np.uint64(50)) & np.uint64(63)).astype(np.int64)]
    for t, h in enumerate(out):
        for j, l in enumerate(ab[::-1]):
            assert np.array_equal(((h >> (3 * j)) & 7)[ok], ((l >> (3 * t)) & 7)[ok]), 'history and key disagree'
    return out


def columns(tab, key, w):
    """For the solver: the two codes of history() in one word per vertex, the column of every block code, and the block (the smaller of it and its flip) of every column."""
    x, y = history(tab, key, w)
    code = np.arange(8 ** w)
    ids, at = np.unique(np.minimum(code, flip(code, w)), return_inverse=True)
    return (x.astype(np.uint64) << np.uint64(32)) | y.astype(np.uint64), at.ravel(), ids


def blocks(theta, ids, w):
    """Theta on all 8^w block codes from the values on ids."""
    full = np.zeros(8 ** w, dtype=np.asarray(theta).dtype)
    full[ids] = theta
    return full[np.minimum(np.arange(8 ** w), flip(np.arange(8 ** w), w))]


# ---- the tie with bounds (TIME_BOUNDS=1, 2026-12-27): a state need not know the last w - 1 letters
#
# For a vertex that knows only the last n < w - 1 columns of x, Theta(last w columns of x) is at most U_n(last n + 1 columns), and Theta(those of F(x)) is at least L_n(..), where
#     U_n(B) >= U_(n+1)(zB),  L_n(B) <= L_(n+1)(zB)  for each of the 8 columns z before B,   U_(w-1) = L_(w-1) = Theta.
# An inequality with U - L in place of Theta - Theta is stronger, so the sum along the strip is bounded as before.  No letters have to be given to all states (on all windows that cost seven
# times the rows, while 72 % of the dual's mass lay on vertices that know five columns anyway).  Slots of 8 numbers (one per new column): Theta 8^(w-1), then U_n and L_n, n = 2 .. w - 2,
# then the empty slot of the vertices near the start.
NMIN = 2                                                   # the last two columns are in the key of a vertex


def known_bits(tab, n):
    """(K, n, 4) array: bit t (0 outer, 1 inner row; + 2 for the next generation) of the j-th last letter (j = 0 the last), -1 if it depends on the path into the state, 16 before the start."""
    K = len(tab)
    k, g = np.nonzero(tab >= 0)
    t = tab[k, g]
    out = np.full((K, n, 4), -1, dtype=np.int8)
    order = np.argsort(t, kind='stable')
    ts = t[order]
    at = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
    for j in range(n):
        for b in range(4):
            x = ((g >> b) & 1).astype(np.int8) if j == 0 else out[k, j - 1, b]
            lo, hi = np.minimum.reduceat(x[order], at), np.maximum.reduceat(x[order], at)
            out[ts[at], j, b] = np.where(lo == hi, hi, -1)     # -1 in x gives lo = -1: then hi = -1 or they differ
        out[0, j] = 16                                         # nothing leads back into the start state
    assert not (t == 0).any(), 'a step leads into the start state'
    return out


def slots(w):
    """First slot of Theta, of U_n and L_n (dicts by n), and the empty slot."""
    o, U, L = 8 ** (w - 1), {}, {}
    for d in (U, L):
        for n in range(NMIN, w - 1):
            d[n] = o
            o += 8 ** n
    return U, L, o


def history_bounds(tab, key, w):
    """Slot of the x term and of the F(x) term per vertex."""
    key = np.asarray(key).astype(np.uint64)
    v = known_bits(np.asarray(tab).astype(np.int64), w - 1)
    U, L, none = slots(w)
    k, q = (((key >> np.uint64(s)) & np.uint64(0x1FFFFFF)).astype(np.int64) for s in (25, 0))
    col = ((key >> np.uint64(50)) & np.uint64(63)).astype(np.int64), (key >> np.uint64(56)).astype(np.int64)
    start = np.zeros(len(key), dtype=bool)
    out = []
    for s, first in ((0, U), (2, L)):
        code, n, on = np.zeros(len(key), dtype=np.int64), np.zeros(len(key), dtype=np.int64), np.ones(len(key), dtype=bool)
        for j in range(w - 1):
            o1, i1, o2, i2 = v[k, j, s], v[k, j, s + 1], v[q, j, s], v[q, j, s + 1]
            start |= (o1 == 16) | (i1 == 16) | (o2 == 16) | (i2 == 16)
            mid = np.maximum(i1, i2)                       # the middle row belongs to both row pairs
            here = (o1 >= 0) & (o2 >= 0) & (mid >= 0)
            c = (o1 & 1) | ((mid & 1) << 1) | ((o2 & 1) << 2)
            if j < 2:
                c0 = (col[j] >> (3 * (s // 2))) & 7
                assert (c == c0)[here & ~start].all(), 'history and key disagree'
                c, here = c0, np.ones(len(key), dtype=bool)
            on &= here
            code += np.where(on, c.astype(np.int64) << (3 * j), 0)
            n += on
        base = np.full(w, 0, dtype=np.int64)
        for m, o in first.items():
            base[m] = o
        out.append(base[n] + code)
    for x in out:
        x[start] = none
    return out


def columns_bounds(tab, key, w):
    """As columns(), for the slots of history_bounds(): (words per vertex, column of every number but the empty slot's, blocks of the Theta columns, rows (i, j) of the links: column i <= column j)."""
    x, y = history_bounds(tab, key, w)
    U, L, none = slots(w)
    code = np.arange(8 ** w)
    ids, at0 = np.unique(np.minimum(code, flip(code, w)), return_inverse=True)
    at, n0 = [at0.ravel()], len(ids)
    for n in list(U) + list(L):                            # one column per block of n + 1 columns and its flip
        c = np.arange(8 ** (n + 1))
        i, a = np.unique(np.minimum(c, flip(c, n + 1)), return_inverse=True)
        at.append(a.ravel() + n0)
        n0 += len(i)
    at = np.concatenate(at)
    assert len(at) == 8 * none
    li, lj = [], []
    for z, first, up in ((x, U, True), (y, L, False)):
        used = np.bincount(z, minlength=none + 1) > 0
        need = None
        for n in first:
            here = np.repeat(used[first[n]:first[n] + 8 ** n], 8)                # blocks of n + 1 columns that a vertex reads
            need = here if need is None else here | np.tile(need, 8)            # or that a shorter one leans on
            B = np.flatnonzero(need)
            kid = (np.arange(8)[:, None] * 8 ** (n + 1) + B[None, :]).ravel()
            c, p = at[(8 * first[n + 1] if n + 1 in first else 0) + kid], at[8 * first[n] + np.tile(B, 8)]
            li.append(c if up else p), lj.append(p if up else c)
    link = np.unique(np.stack([np.concatenate(li), np.concatenate(lj)]), axis=1) if li else np.zeros((2, 0), dtype=np.int64)
    return (x.astype(np.uint64) << np.uint64(32)) | y.astype(np.uint64), at, ids, link


def with_bounds(theta, at, ids, w):
    """The columns of columns_bounds() from Theta on ids: every U_n the largest, every L_n the least value of Theta above it."""
    U, L, none = slots(w)
    out = np.zeros(int(at.max()) + 1)
    out[:len(ids)] = theta
    full = out[at[:8 ** w]]
    for first, f in ((U, np.max), (L, np.min)):
        g = full
        for n in sorted(first, reverse=True):
            g = f(g.reshape(8, -1), axis=0)
            out[at[8 * first[n]:8 * first[n] + 8 ** (n + 1)]] = g
    return out


def link_multipliers(mass_x, mass_y, at, link, w):
    """Multipliers of the links that balance U and L for given sums of the row multipliers by number of the x slots and of the F(x) slots: what arrives at U_n(B) goes on to the blocks zB in
    proportion to the mass seen on them."""
    U, L, none = slots(w)
    occ = {w - 1: (mass_x + mass_y)[:8 ** w]}
    for n in sorted(U, reverse=True):
        own = mass_x[8 * U[n]:8 * U[n] + 8 ** (n + 1)] + mass_y[8 * L[n]:8 * L[n] + 8 ** (n + 1)]
        occ[n] = own + occ[n + 1].reshape(8, -1).sum(0)
    pair, val = [], []
    N = int(at.max()) + 1
    for first, mass, up in ((U, mass_x, True), (L, mass_y, False)):
        come = 0
        for n in sorted(first):
            tot = mass[8 * first[n]:8 * first[n] + 8 ** (n + 1)] + come
            o = occ[n + 1].reshape(8, -1)
            s = o.sum(0)
            lam = (tot * np.where(s > 0, o / np.where(s > 0, s, 1), 1 / 8)).ravel()
            e = np.flatnonzero(lam)
            c, p = at[(8 * first[n + 1] if n + 1 in first else 0) + e], at[8 * first[n] + e % 8 ** (n + 1)]
            pair.append((c * N + p) if up else (p * N + c)), val.append(lam[e])
            come = lam
    pair, val = np.concatenate(pair), np.concatenate(val)
    key = link[0] * N + link[1]
    o = np.argsort(key)
    i = np.minimum(np.searchsorted(key, pair, sorter=o), len(key) - 1)
    assert (key[o[i]] == pair).all(), 'mass on a block without links'
    return np.bincount(o[i], val, len(key))
