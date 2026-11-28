"""HB, exactly, for every period-2 configuration of vertical period p (ROADMAP track B, 2026-11-28).

A configuration of vertical period p is a walk on two-column strips (p rows, both generations);
an edge is a cyclic 3 x p word (`hall.cyclic_words`) and carries its middle column.  HB for all
finite Q is equivalent (max-flow min-cut and compactness) to the existence of an HB flow, which can
be averaged over vertical translations, so to a p-periodic flow, so to the cut condition for
vertically periodic Q: finite in the horizontal direction.  Labels: Q on the cells of the word.
Edge weight: 2 (#S - #D) in Q in the middle column, minus the cut edges inside the middle column
(cyclically) and between the middle and the right column.  HB holds iff no walk from an empty
label to an empty label has positive weight (Bellman-Ford on the labelled graph).
The labels are pruned at the middle column as in hb_violator_sat (a violator of largest value per
period and fewest cells: dead cells in Q have their 4 orthogonal neighbours in Q, rotors >= 3,
stators >= 2; cells outside Q have fewer), valid for p >= 3 (four distinct orthogonal neighbours).
Control: SCALE=4 tests the false inequality with constant 1/4 (pruning off); it must fail.
usage (from search/): [SCALE=2] [PRUNE=1] python3 hb_vperiod.py PMIN PMAX"""
import os
import sys
import time
import numpy as np

SCALE = int(os.environ.get('SCALE', 2))     # weight of the excess: 2 is HB (constant 1/2); 4 is constant 1/4
PRUNE = os.environ.get('PRUNE', '1') == '1' and SCALE == 2

sys.path.insert(0, '../src')
from gol_density import hall      # noqa: E402


def test(p, maxpass=5000):
    t0 = time.time()
    x = hall.cyclic_words(p)
    n_words = len(x)

    def col_key(lo):
        k = np.zeros(len(x), dtype=np.int64)
        for j in range(p):
            r = x[:, j].astype(np.int64)
            k |= (((r >> lo) & 3) | (((r >> (3 + lo)) & 3) << 2)) << (4 * j)
        return k
    while True:                                   # words on bi-infinite walks
        kl, kr = col_key(0), col_key(1)
        both = np.intersect1d(np.unique(kl), np.unique(kr), assume_unique=True)
        keep = np.isin(kl, both) & np.isin(kr, both)
        if keep.all():
            break
        x = x[keep]
    x = x.astype(np.int64)
    kl, kr = col_key(0), col_key(1)
    a = np.zeros((len(x), 3, p), dtype=np.int64)  # a[:, c, j]: generation 0 at column c, row j
    b = np.zeros_like(a)
    for j in range(p):
        for c in range(3):
            a[:, c, j] = (x[:, j] >> c) & 1
            b[:, c, j] = (x[:, j] >> (3 + c)) & 1
    S = a & b
    Dd = (1 - a) & (1 - b)
    R = 1 - S - Dd
    srcs, dsts, wts = [], [], []
    for mask in range(1 << (3 * p)):
        lab = np.array([[(mask >> (3 * j + c)) & 1 for j in range(p)] for c in range(3)])    # (3, p)
        mid = lab[1]
        # minimality pruning at the middle column (vectorized over words)
        nq = lab[0] + lab[2] + np.roll(mid, 1) + np.roll(mid, -1)                            # (p,)
        okw = np.ones(len(x), dtype=bool)
        for j in (range(p) if PRUNE else ()):
            n = nq[j]
            if mid[j]:
                okw &= ~((Dd[:, 1, j] == 1) & (n < 4)) & ~((R[:, 1, j] == 1) & (n < 3)) & ~((S[:, 1, j] == 1) & (n < 2))
            else:
                okw &= ~((Dd[:, 1, j] == 1) & (n == 4)) & ~((R[:, 1, j] == 1) & (n >= 3)) & ~((S[:, 1, j] == 1) & (n >= 2))
        if not okw.any():
            continue
        idx = np.flatnonzero(okw)
        w = SCALE * (S[idx, 1, :] * mid).sum(axis=1) - SCALE * (Dd[idx, 1, :] * mid).sum(axis=1)
        cut = int((mid != np.roll(mid, -1)).sum()) + int((mid != lab[2]).sum())
        w = w - cut
        lbits_l = int(sum(lab[c][j] << (2 * j + c) for j in range(p) for c in (0, 1)))
        lbits_r = int(sum(lab[c + 1][j] << (2 * j + c) for j in range(p) for c in (0, 1)))
        srcs.append(kl[idx] * (1 << (2 * p)) + lbits_l)
        dsts.append(kr[idx] * (1 << (2 * p)) + lbits_r)
        wts.append(w)
    src, dst, wt = np.concatenate(srcs), np.concatenate(dsts), np.concatenate(wts).astype(np.int64)
    nodes, inv = np.unique(np.concatenate([src, dst]), return_inverse=True)
    E = len(wt)
    si, di = inv[:E], inv[E:]
    empty = (nodes % (1 << (2 * p))) == 0
    g = np.where(empty, 0, -(1 << 50)).astype(np.int64)
    passes = hall._longest_paths(si, di, wt, g, maxpass)
    diverged = passes > maxpass
    best = int(g[empty].max())
    holds = (not diverged) and best <= 0
    print(f"p = {p}: {n_words} cyclic words, {len(x)} on bi-infinite walks; {len(nodes)} labelled states, {E} edges; "
          f"passes {passes}{' (diverged: a positive cycle)' if diverged else ''}; best empty-to-empty weight {best}; "
          f"HB {'HOLDS for every' if holds else 'FAILS for some'} configuration of vertical period {p} ({time.time() - t0:.0f}s)", flush=True)
    return holds


if __name__ == '__main__':
    for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        test(p)
