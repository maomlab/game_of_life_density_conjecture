"""Marked strips (2026-12-25): the row pairs carry the positions of the outside windows of their neighbours.

Fix a class set G (MARKS=classes.json).  In a configuration every window is marked: 1 if it is outside G.  A row pair (r, s)
is read with two marks per column: mu(x), the mark of the window centred at (r, x), which needs the row above, and nu(x), the
mark of the window centred at (s, x), which needs the row below.  In a strip (a, b, c) the marks of the middle row are the
strip's own windows ("act"); the marks of a's windows and of c's windows are not determined by the strip: both values are
allowed ("guess"), as long as the automata below stay alive.  Every configuration has such marks for all its row pairs, and a
row pair gets the same marks in the two strips that contain it, so phi(state, letter, marks) telescopes: this is a relational
skeleton in the sense of [SG prop:relational], total on all windows.  [SG prop:columns] (labels passed from row to row in one
column never help) does not apply, because the marks are tied along the row: the marked extension automaton accepts (u, mu)
iff some row above u has its windows outside G exactly at the marked columns.  It never restarts.  Without marks this is the
depth-1 extension automaton of G, with a mark it goes on through an outside window.

Letters of a marked skeleton: g | mu << 4 | nu << 5 (64); the bottom pair is read upside down, so its mu is the mark of c.
The state: the components of the cascade (they read g only), the pair (marked automaton above, marked automaton below), and
D_w.  Truncated by CASCADE_KEEP as in strip_cascade_skel.py; the marked pair is the last component of the prefixes.
"""
import os

import numpy as np

import strip_sym as SY
from gol_density import pairwin
from gol_density import strips as S

FLIP = np.array([SY.flip_pair(g) for g in range(16)])
SWAP = np.array([SY.swap_pair(g) for g in range(16)])


def letter_perms(nl):
    """The generation swap and the vertical flip on the letters (16, 32: one mark, 64: two marks, exchanged by the flip)."""
    e = np.arange(nl)
    g, m = e & 15, e >> 4
    if nl == 64:
        return SWAP[g] | (m << 4), FLIP[g] | ((m >> 1) << 4) | ((m & 1) << 5)
    return SWAP[g] | (m << 4), FLIP[g] | (m << 4)


def iso(T1, T2, perm):
    """m with m(T1[k, g]) = T2[m(k), perm[g]], m(0) = 0; -1 where T1 is not reached from 0."""
    m = np.full(len(T1), -1, dtype=np.int64)
    m[0] = 0
    front = np.array([0])
    while len(front):
        a, b = T1[front], T2[m[front]][:, perm]
        if ((a < 0) != (b < 0)).any():
            raise ValueError('skeleton not symmetric (reject mismatch)')
        a, b = a[a >= 0], b[b >= 0]
        new = m[a] < 0
        m[a[new]] = b[new]
        if (m[a] != b).any():
            raise ValueError('skeleton map inconsistent')
        front = np.unique(a[new])
    return m


def moore(T):
    """Merge states with the same language (-1 = reject); state 0 stays 0, unreachable or dead states must not occur."""
    n = len(T)
    TT = np.vstack([np.where(T < 0, n, T), np.full((1, T.shape[1]), n)])
    part, k = np.zeros(n + 1, dtype=np.int64), 2
    part[n] = 1
    while True:
        new = part.copy()
        for g in range(T.shape[1]):
            _, new = np.unique(new * (n + 2) + part[TT[:, g]], return_inverse=True)
        k2, part = int(new.max()) + 1, new.astype(np.int64)
        if k2 == k:
            break
        k = k2
    rep = np.zeros(k, dtype=np.int64)
    rep[part[::-1]] = np.arange(n + 1)[::-1]
    live = np.sort(rep[np.arange(k) != part[n]])                 # by first member: the start state first
    num = np.full(k, -1, dtype=np.int64)
    num[part[live]] = np.arange(len(live))
    return num[part[TT[live]]]


def marked_extension(G):
    """The automaton "a row above exists whose windows (centred on the upper row) are outside G exactly at the marks", over
    letters g | mu << 4; the mark belongs to the window of the last three columns.  Minimized."""
    adm = np.zeros(1 << 18, dtype=bool)
    good = adm.copy()
    code = lambda w: (lambda t: (t[0] << 12) | (t[1] << 6) | t[2])(S.window_letters(int(w)))   # noqa: E731
    adm[[code(w) for w in np.flatnonzero(pairwin.admissible_table())]] = True
    good[[code(w) for w in G]] = True
    x, g = np.arange(4)[:, None], np.arange(16)[None, :]
    pc = ((x & 1) | (g & 1) << 1 | ((g >> 1) & 1) << 2 | (x >> 1) << 3 | ((g >> 2) & 1) << 4 | ((g >> 3) & 1) << 5).T
    idx = (pc[:, None, None, :, None, None] << 12) | (pc[None, :, None, None, :, None] << 6) | pc[None, None, :, None, None, :]
    A = np.stack([good[idx], adm[idx] & ~good[idx]])              # [mark, u2, u1, u0, prev, cur, new]
    pw = (1 << np.arange(16)).astype(np.int64)
    pack = lambda v, a, b: (v.reshape(len(v), 16) @ pw) | (a << 16) | (b << 20)   # noqa: E731
    two = np.array([[0xffff | (a << 16) | (b << 20) for b in range(16)] for a in range(16)])
    seen = np.unique(two)
    front, ks, ts = seen, [], []
    while len(front):
        v = ((front[:, None] >> np.arange(16)) & 1).astype(bool).reshape(-1, 4, 4)
        a, b = (front >> 16) & 15, (front >> 20) & 15
        nx = np.full((len(front), 32), -1, dtype=np.int64)
        for m in range(2):
            for c in range(16):
                z = (v[:, :, :, None] & A[m, a, b, c]).any(axis=1)
                ok = z.any(axis=(1, 2))
                nx[ok, 16 * m + c] = pack(z[ok], b[ok], np.int64(c))
        ks.append(front)
        ts.append(nx)
        q = np.unique(nx)
        q = q[q >= 0]
        front = q[~np.isin(q, seen, assume_unique=True)]
        seen = np.union1d(seen, front)
    ks, ts = np.concatenate(ks), np.concatenate(ts)
    o = np.argsort(ks)
    T = np.full((17 + len(ks), 32), -1, dtype=np.int64)
    for m in range(2):
        T[0, 16 * m:16 * m + 16] = 1 + np.arange(16)
        T[1:17, 16 * m:16 * m + 16] = 17 + np.searchsorted(ks[o], two)
    T[17:] = np.where(ts[o] >= 0, 17 + np.searchsorted(ks[o], np.maximum(ts[o], 0)), -1)
    return moore(T)


class Components:
    """The components side by side, stepped on arrays of states [n, 2 C] (u_1, d_1, u_2, d_2, ..): the cascade
    (strip_cascade_skel.cascade_parts) and, with ``marks``, the marked pair as the last one."""

    def __init__(self, W, depth, marks=None):
        from strip_cascade_skel import cascade_parts
        parts = cascade_parts(W, depth) if depth else []
        tb = lambda w, j, d: S.skeleton_table(S.extension_skeleton(w, j, d)).astype(np.int64)   # noqa: E731
        self.U, self.D = [tb(w, j, 'up') for w, j, _ in parts], [tb(w, j, 'down') for w, j, _ in parts]
        self.first, self.nl = [f for *_, f in parts], 16
        self.marked = marks is not None
        if self.marked:
            T = marked_extension(marks)
            self.U.append(T)
            self.D.append(T[:, FLIP[np.arange(32) & 15] | (np.arange(32) & 16)])
            self.first.append(True)
            self.nl = 64
        self.n = len(self.U)
        pm = [letter_perms(T.shape[1]) for T in self.U]
        self.su, self.sd = [iso(T, T, p[0]) for T, p in zip(self.U, pm)], [iso(T, T, p[0]) for T, p in zip(self.D, pm)]
        self.ud = [iso(a, b, p[1]) for a, b, p in zip(self.U, self.D, pm)]
        self.du = [iso(b, a, p[1]) for a, b, p in zip(self.U, self.D, pm)]

    def step(self, st, e):
        """st in place; e: letters (g | mu << 4 | nu << 5).  Returns the mask of dead states (marks without a row)."""
        g, forced = e & 15, np.zeros(len(st), dtype=bool)
        for j in range(self.n - self.marked):
            nu, nd = self.U[j][st[:, 2 * j], g], self.D[j][st[:, 2 * j + 1], g]
            if self.first[j]:
                forced = np.zeros(len(st), dtype=bool)
            forced = forced | (nu < 0) | (nd < 0)
            st[:, 2 * j] = np.where(forced, np.maximum(self.U[j][0, g], 0), nu)
            st[:, 2 * j + 1] = np.where(forced, np.maximum(self.D[j][0, g], 0), nd)
        if not self.marked:
            return np.zeros(len(st), dtype=bool)
        nu = self.U[-1][st[:, -2], g | (((e >> 4) & 1) << 4)]
        nd = self.D[-1][st[:, -1], g | (((e >> 5) & 1) << 4)]
        dead = (nu < 0) | (nd < 0)
        st[:, -2], st[:, -1] = np.maximum(nu, 0), np.maximum(nd, 0)
        return dead

    def images(self, x):
        """The states of the swapped, the flipped and the swapped flipped words (prefixes allowed)."""
        n = x.shape[1] // 2
        sw = np.stack([(self.su if i % 2 == 0 else self.sd)[i // 2][x[:, i]] for i in range(2 * n)], axis=1)
        fl = lambda y: np.stack([self.du[i // 2][y[:, i + 1]] if i % 2 == 0 else self.ud[i // 2][y[:, i - 1]] for i in range(2 * n)], axis=1)   # noqa: E731
        return x, sw, fl(x), fl(sw)


class Lists:
    """CASCADE_KEEP: the prefixes that are remembered; cut(st) sets the components from the first unlisted prefix on to 0."""

    def __init__(self, C, z):
        self.C, self.codes = C, []
        pid_of = None
        for j in range(1, C.n + 1):
            k = z[f'keep_{j}'].astype(np.int64)
            assert k.shape[1] == 2 * j
            pid = np.zeros(len(k), dtype=np.int64)
            for i in range(1, j):
                pid = self.find(i, pid, k[:, 2 * i - 2], k[:, 2 * i - 1])
            ok = pid >= 0                                        # a prefix whose own prefix is missing cannot be reached
            zero = (k[:, -2:] == 0).all(axis=1)
            code = self.code(j, pid, k[:, -2], k[:, -1])[ok & ~zero]
            # "nothing read" at depth j is always allowed after a listed prefix
            up = np.arange(len(self.codes[-1]) if j > 1 else 1, dtype=np.int64)
            self.codes.append(np.unique(np.concatenate([code, self.code(j, up, 0, 0)])))
        del pid_of

    def code(self, j, pid, u, d):
        nu, nd = len(self.C.U[j - 1]), len(self.C.D[j - 1])
        return pid * (nu * nd) + u * nd + d

    def find(self, j, pid, u, d):
        c, x = self.codes[j - 1], self.code(j, pid, u, d)
        i = np.minimum(np.searchsorted(c, x), len(c) - 1)
        return np.where((c[i] == x) & (pid >= 0), i, -1)

    def cut(self, st):
        """In place; returns the number of the (full) prefix."""
        pid, gone = np.zeros(len(st), dtype=np.int64), np.zeros(len(st), dtype=bool)
        for j in range(1, self.C.n + 1):
            i = self.find(j, pid, st[:, 2 * j - 2], st[:, 2 * j - 1])
            gone |= i < 0
            st[gone, 2 * j - 2:2 * j] = 0
            i = np.where(gone, self.find(j, pid, np.zeros(len(st), dtype=np.int64), np.zeros(len(st), dtype=np.int64)), i)
            assert (i >= 0).all()
            pid = i
        return pid


def table(W, depth, marks, keep, forbid, log=print):
    """The truncated skeleton x D_w as a table over 16 or 64 letters (-1 = reject), by a search from the start state."""
    C = Components(W, depth, marks)
    log(f'components (up): {[len(T) for T in C.U]} states; letters {C.nl}')
    Ls = Lists(C, keep)
    log(f'listed prefixes: {[len(c) for c in Ls.codes]}')
    from strip_forbid import forbid_factor
    F = np.asarray(S.skeleton_table(forbid_factor(forbid))).astype(np.int64) if forbid else np.zeros((1, 16), dtype=np.int64)
    nF = len(F)
    comps = np.zeros((1, 2 * C.n), dtype=np.int64)
    pid = Ls.cut(comps)
    keys, order = pid * nF, None                                 # state = (prefix number, D_w state)
    sk, sc, sf = keys.copy(), comps, np.zeros(1, dtype=np.int64)
    rows, front = [], np.array([0])
    e = np.arange(C.nl)
    while len(front):                                            # states are numbered in the order found
        cur, f0 = sc[front], sf[front]
        x, ee = np.repeat(cur, C.nl, axis=0), np.tile(e, len(front))
        dead = C.step(x, ee)
        nf = F[np.repeat(f0, C.nl), ee & 15]
        dead |= nf < 0
        p = Ls.cut(x)
        k = np.where(dead, -1, p * nF + np.maximum(nf, 0))
        rows.append(k)
        u, i = np.unique(k, return_index=True)
        u, i = u[u >= 0], i[u >= 0]
        o = np.argsort(sk) if order is None else order
        at = np.minimum(np.searchsorted(sk[o], u), len(sk) - 1)
        new = sk[o][at] != u
        front = np.arange(len(sk), len(sk) + int(new.sum()))
        sk, sc, sf = np.concatenate([sk, u[new]]), np.concatenate([sc, x[i[new]]]), np.concatenate([sf, u[new] % nF])
        order = np.argsort(sk)
    k = np.concatenate(rows)
    at = np.minimum(np.searchsorted(sk[order], np.maximum(k, 0)), len(sk) - 1)
    T = np.where(k >= 0, order[at], -1).reshape(-1, C.nl)
    assert (sk[T[T >= 0]] == k.reshape(-1, C.nl)[T >= 0]).all()
    awake = int((sc[:, -2:] != 0).any(axis=1).sum()) if C.marked else 0
    log(f'skeleton: {len(T)} states' + (f', {awake} with the marked component awake' if C.marked else ''))
    assert awake or not C.marked, 'the marked component never wakes: the lists switch the marks off'
    return T
