"""The cost-counting skeleton (2026-12-25): the depth-1 cascade without restarts.

The cascade of a class set G keeps the set of rows that fit above a row pair with windows of G only, and forgets
everything when that set is empty (a restart).  On all windows this is where the excess over G comes from: every outside
window restarts the runs.  Here the state keeps, for every (previous, current) pair of cells of the row above, the least
number of windows outside G that such a row has needed so far, up to a common constant: a min-plus version of the subset
construction,

    v'(cur, new) = min over prev of v(prev, cur) + w(prev, cur, new),   w = 0 in G, 1 outside G, 'cap' if not admissible,

normalized to min v = 0 and capped at C + 1 (which then reads "C + 1 or more, or impossible").  When no row of G-windows
fits, the cheapest rows with an outside window take over: nothing is forgotten.  The automaton is deterministic and total
(there is no dead state), so phi on its states is sound on any window set, for any G and C.  States are merged when all
later cost increments agree (Moore), which keeps what the counting can see.

cost_table(G, C): the automaton for the row above.  weighted_pair(G, C): up x down, closed under the vertical flip.
"""
import numpy as np

from gol_density import pairwin
from gol_density import strips as S

FLIP = np.array([((g & 1) << 1) | ((g >> 1) & 1) | ((g & 4) << 1) | ((g >> 1) & 4) for g in range(16)])


def moore(T, out):
    """Merge the states of a total automaton with outputs out[state, letter]; state 0 keeps number 0."""
    _, part = np.unique(out, axis=0, return_inverse=True)
    part = part.ravel().astype(np.int64)
    k = int(part.max()) + 1
    while True:
        new = part.copy()
        for g in range(16):
            _, new = np.unique(new * (k + 1) + part[T[:, g]], return_inverse=True)
        k2, part = int(new.max()) + 1, new.astype(np.int64)
        if k2 == k:
            break
        k = k2
    rep = np.zeros(k, dtype=np.int64)
    rep[part[::-1]] = np.arange(len(T))[::-1]
    order = np.argsort(rep)                       # by first member: the start state first
    num = np.empty(k, dtype=np.int64)
    num[order] = np.arange(k)
    return num[part[T[rep[order]]]], num[part]


def cost_table(G, C=1, maxn=20_000_000):
    adm = np.zeros(1 << 18, dtype=bool)
    good = adm.copy()
    code = lambda w: (lambda t: (t[0] << 12) | (t[1] << 6) | t[2])(S.window_letters(int(w)))   # noqa: E731
    adm[[code(w) for w in np.flatnonzero(pairwin.admissible_table())]] = True
    good[[code(w) for w in G]] = True
    cap = C + 1
    assert 1 <= cap <= 3
    x, g = np.arange(4)[:, None], np.arange(16)[None, :]
    col = (x & 1) | (g & 1) << 1 | ((g >> 1) & 1) << 2 | (x >> 1) << 3 | ((g >> 2) & 1) << 4 | ((g >> 3) & 1) << 5
    pc = col.T                                    # pc[letter, cells of the row above]
    idx = (pc[:, None, None, :, None, None] << 12) | (pc[None, :, None, None, :, None] << 6) | pc[None, None, :, None, None, :]
    w = np.where(good[idx], 0, np.where(adm[idx], 1, cap)).astype(np.int8)     # [u2, u1, u0, prev, cur, new]
    sh = 2 * np.arange(16, dtype=np.int64)
    pack = lambda v, a, b: (v.reshape(len(v), 16).astype(np.int64) << sh).sum(1) | (a << 32) | (b << 36)   # noqa: E731
    # states 0: start, 1..16: one letter read; then (costs, last two letters)
    two = np.array([[pack(np.zeros((1, 4, 4), dtype=np.int8), np.int64(a), np.int64(b))[0] for b in range(16)] for a in range(16)])
    seen = np.unique(two)
    front, ks, ts, os_ = seen, [], [], []
    while len(front):
        for lo in range(0, len(front), 1 << 17):
            f = front[lo:lo + (1 << 17)]
            v = ((f[:, None] >> sh) & 3).astype(np.int8).reshape(-1, 4, 4)
            a, b = (f >> 32) & 15, (f >> 36) & 15
            nx, inc = np.empty((len(f), 16), dtype=np.int64), np.empty((len(f), 16), dtype=np.int8)
            for c in range(16):
                z = np.minimum((v[:, :, :, None] + w[a, b, c]).min(axis=1), cap)
                m = z.reshape(len(z), 16).min(axis=1)
                nx[:, c], inc[:, c] = pack(z - m[:, None, None], b, np.int64(c)), m
            ks.append(f)
            ts.append(nx)
            os_.append(inc)
        q = np.unique(np.concatenate(ts[-((len(front) - 1) // (1 << 17) + 1):]))
        front = q[~np.isin(q, seen, assume_unique=True)]
        seen = np.union1d(seen, front)
        assert len(seen) < maxn, len(seen)
    ks, ts, os_ = np.concatenate(ks), np.concatenate(ts), np.concatenate(os_)
    o = np.argsort(ks)
    T = np.empty((17 + len(ks), 16), dtype=np.int64)
    out = np.zeros(T.shape, dtype=np.int64)
    T[0] = 1 + np.arange(16)
    T[1:17] = 17 + np.searchsorted(ks[o], two)
    T[17:] = 17 + np.searchsorted(ks[o], ts[o])
    out[17:] = os_[o]
    Tm, num = moore(T, out)
    return Tm, len(T)


def weighted_pair(G, C=1, log=None):
    """The skeleton (up, down): the down automaton is the up one read on flipped letters (G is closed under the flip)."""
    U, raw = cost_table(G, C)
    if log:
        log(f'cost automaton: {len(G)} windows, cap {C}: {raw} states, {len(U)} after merging')
    return S.Skeleton(lambda s, g: (int(U[s[0], g]), int(U[s[1], FLIP[g]])), (0, 0), f'cost{C}')
