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


def forbid_skeleton(w, log=None):
    """D_w (rejects a row-pair word with a factor in F_up(w) or F_down(w)), minimized, as a strips.Skeleton."""
    fu, fd = forbidden(w)
    bad = fu | fd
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
        log(f'D_{w}: {int(fu.sum())} factors with no row above, {int(fd.sum())} with no row below, '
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
    return S.Skeleton(fn, 0, f'forbid{w}')


if __name__ == '__main__':
    for w in map(int, sys.argv[1:] or ['3', '4']):
        forbid_skeleton(w, log=print)
