"""Forbidden-factor pruning on all windows (2026-12-16; [CR] I.1, paper/period2_09_cascade_roadmap).

Every row pair of a period-2 configuration has a row above it and a row below it whose windows are
admissible.  So a row-pair word containing a factor of width w with no such row segment (the w - 2 interior
windows admissible) never occurs: the automaton D_w that keeps the last w - 1 letters and rejects on such a
factor is sound for every window set contained in the admissible windows.  Read side by side with the
cascade (a total automaton), the product is sound on all windows and prunes.

forbidden(w): the sets F_up(w), F_down(w) of pair-letter w-tuples with no row above / below, against all
44 919 admissible windows.  forbid_skeleton(w): D_w as a strips.Skeleton, minimized (Moore partition
refinement over the definite automaton on the last w - 1 letters, plus the short prefixes), so that letters
the pruning cannot tell apart are merged.

Measured at depth 1 on the 69's all-window coupled fake (search/strip_fake_diag.py): 23.8 % of its mass lies on
cycles that do not extend (all mixed; they are the cheap balancers, contribution -0.006 to the mean), least
forbidden width 4 (7.7 %), 5 (7.6 %), 6 (5.1 %).
"""
import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def _adml():
    adm = np.flatnonzero(pairwin.admissible_table())
    A = np.zeros((64, 64, 64), bool)
    for w in adm.tolist():
        A[S.window_letters(int(w))] = True
    return A


def _cols():
    """col_up[x, u]: the column letter with new-row cells x above the pair u; col_dn[u, y] below."""
    up = np.zeros((4, 16), np.int64)
    dn = np.zeros((16, 4), np.int64)
    for x in range(4):
        for u in range(16):
            d = 0
            for t in (0, 1):
                d |= ((x >> t) & 1) << (3 * t) | ((u >> (2 * t)) & 1) << (1 + 3 * t) | ((u >> (2 * t + 1)) & 1) << (2 + 3 * t)
            up[x, u] = d
            e = 0
            for t in (0, 1):
                e |= ((u >> (2 * t)) & 1) << (3 * t) | ((u >> (2 * t + 1)) & 1) << (1 + 3 * t) | ((x >> t) & 1) << (2 + 3 * t)
            dn[u, x] = e
    return up, dn


def forbidden(w):
    """Boolean arrays fu, fd of shape (16,)*w: True where the pair-letter w-tuple has no row above / below."""
    A = _adml()
    up, dn = _cols()
    out = []
    for col in (lambda x, u: up[x, u], lambda x, u: dn[u, x]):
        # reach[t][x_{i-1}, x_i] over prefixes, vectorized over all tuples: shape (16,)*len + (4, 4)
        # start: the first two letters, any two cells
        R = np.ones((16, 16, 4, 4), bool)
        for q in range(2, w):
            # extend by letter u_q: window centred at position q-1 = (col(x_{q-2}, u_{q-2}), col(x_{q-1}, u_{q-1}), col(x_q, u_q))
            sh = R.shape[:-2]
            new = np.zeros(sh + (16, 4, 4), bool)
            uprev2 = np.arange(16)
            # letters u_{q-2}, u_{q-1} are the last two tuple axes of R
            for a in range(4):
                for b in range(4):
                    for c in range(4):
                        # ok[u2, u1, u0] = A[col(a,u2), col(b,u1), col(c,u0)]
                        ok = A[col(a, uprev2)[:, None, None], col(b, uprev2)[None, :, None], col(c, uprev2)[None, None, :]]
                        src = R[..., a, b]                      # shape sh
                        new[..., b, c] |= src[..., None] & ok.reshape((1,) * (len(sh) - 2) + (16, 16, 16))
            R = new
        out.append(~R.any(axis=(-2, -1)))
    return out[0], out[1]


def _newpair(x, u, direction):
    """The row pair formed by the new row x and the adjacent row of the pair u (x above: (x, upper u))."""
    p = 0
    for t in (0, 1):
        if direction == 'up':
            p |= ((x >> t) & 1) << (2 * t) | ((u >> (2 * t)) & 1) << (2 * t + 1)
        else:
            p |= ((u >> (2 * t + 1)) & 1) << (2 * t) | ((x >> t) & 1) << (2 * t + 1)
    return p


def forbidden2(w):
    """(2026-12-19, [CA] I.5: joint extension by two rows, width-limited) Boolean arrays f2u, f2d of shape
    (16,)*w: True where the pair-letter w-tuple has no two rows above (resp. below) with every interior window
    admissible, in both new row pairs.  Contains forbidden(w)."""
    A = _adml()
    up, dn = _cols()
    NP = {d: np.array([[_newpair(x, u, d) for u in range(16)] for x in range(4)], np.int64) for d in ('up', 'down')}
    out = []
    for d in ('up', 'down'):
        col = (lambda x, u: up[x, u]) if d == 'up' else (lambda x, u: dn[u, x])
        npr = NP[d]
        L = np.arange(16)
        # R[..., x_{q-2}, x_{q-1}, y_{q-2}, y_{q-1}] over prefixes; y is the row beyond x
        R = np.ones((16, 16, 4, 4, 4, 4), bool)
        for q in range(2, w):
            sh = R.shape[:-4]
            new = np.zeros(sh + (16, 4, 4, 4, 4), bool)
            for a in range(4):
                for b in range(4):
                    for c in range(4):
                        okx = A[col(a, L)[:, None, None], col(b, L)[None, :, None], col(c, L)[None, None, :]]
                        va, vb, vc = npr[a], npr[b], npr[c]          # new pair letters, per u letter
                        for p_ in range(4):
                            for q_ in range(4):
                                src = R[..., a, b, p_, q_]
                                if not src.any():
                                    continue
                                for r_ in range(4):
                                    oky = A[col(p_, va)[:, None, None], col(q_, vb)[None, :, None], col(r_, vc)[None, None, :]]
                                    ok = (okx & oky).reshape((1,) * (len(sh) - 2) + (16, 16, 16))
                                    new[..., b, c, q_, r_] |= src[..., None] & ok
            R = new
        out.append(~R.any(axis=(-4, -3, -2, -1)))
    return out[0], out[1]


def forbid_skeleton(w, log=None, rows=1, side='both'):
    """D_w (rejects a row-pair word with a factor in F_up(w) or F_down(w)), minimized, as a strips.Skeleton.
    rows=2: the two-row version (forbidden2).  side='up' / 'down': reject on F_up(w) / F_down(w) only (the
    split form, FORBID_SPLIT=1: the product of the two is the same pruning, and its states map to the up
    automaton of the word and of its flip, which a Lean ProdCert needs)."""
    fu, fd = forbidden(w) if rows == 1 else forbidden2(w)
    bad = fu | fd if side == 'both' else (fu if side == 'up' else fd)
    m = w - 1
    # raw states: tuples of the last <= m letters
    states = [()]
    for ln in range(1, m + 1):
        states += list(itertools.product(range(16), repeat=ln))
    sid = {s: i for i, s in enumerate(states)}
    DEAD_ = len(states)
    n = len(states) + 1
    T = np.full((n, 16), DEAD_, np.int64)
    for s in states:
        for g in range(16):
            t = s + (g,)
            if len(t) == w and bad[t]:
                continue
            T[sid[s], g] = sid[t[-m:]] if len(t) > m else sid[t]
    # Moore refinement: start from {dead} vs {alive}
    part = np.zeros(n, np.int64)
    part[DEAD_] = 1
    while True:
        sig = np.concatenate([part[:, None], part[T]], axis=1)
        _, new = np.unique(sig, axis=0, return_inverse=True)
        new = new.ravel()
        if len(np.unique(new)) == len(np.unique(part)):
            part = new
            break
        part = new
    # minimized automaton over the classes reachable from the start
    cls_dead = part[DEAD_]
    reach, order = {part[0]}, [part[0]]
    rep = {}
    for i in range(n):
        rep.setdefault(part[i], i)
    i = 0
    while i < len(order):
        c = order[i]
        i += 1
        for g in range(16):
            d = part[T[rep[c], g]]
            if d != cls_dead and d not in reach:
                reach.add(d)
                order.append(d)
    if log:
        log(f'D_{w}{"^2" if rows == 2 else ""}: {int(fu.sum())} factors with no row{"s" if rows == 2 else ""} above, {int(fd.sum())} with no row below, '
            f'{int(bad.sum())} forbidden of {16 ** w}; minimized automaton {len(order)} states '
            f'(from {len(states)})')
    num = {c: j for j, c in enumerate(order)}
    tabm = np.full((len(order), 16), -1, np.int64)
    for c in order:
        for g in range(16):
            d = part[T[rep[c], g]]
            tabm[num[c], g] = -1 if d == cls_dead else num[d]

    def fn(s_, g):
        if s_ == S.DEAD:
            return S.DEAD
        x = int(tabm[s_, g])
        return S.DEAD if x < 0 else x
    return S.Skeleton(fn, 0, f'forbid{w}' + ('r2' if rows == 2 else '') + ('' if side == 'both' else side))


def forbid_factor(w, log=None):
    """The pruning factor as the pipelines read it: D_w, or with FORBID_SPLIT=1 the product of D_w^up and
    D_w^down (each minimized)."""
    if os.environ.get('FORBID_SPLIT'):
        return S.product_skeleton(forbid_skeleton(w, log, side='up'), forbid_skeleton(w, log, side='down'))
    return forbid_skeleton(w, log)


if __name__ == '__main__':
    rows_ = int(os.environ.get('ROWS', '1'))
    for w in map(int, sys.argv[1:] or ['3', '4']):
        forbid_skeleton(w, log=print, rows=rows_)
