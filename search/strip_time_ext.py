"""The complete pruning for pairs (x, F(x)) (2026-12-26): row pairs that some row of x above (and some row below) continues.

For all periods a row pair (rows i, i + 1 of x and of y = F(x)) has rows above exactly if ONE row i + 2 of x gives y on row i + 1: the rows further out are free, y is whatever F makes of them.  So the
extension automaton of one row is the whole truth, for every width and every number of rows, and it is small: 204 states above, 204 below, 4 972 together (period 2: thousands of words, never complete).

usage: ALL_PERIODS=1 python3 search/strip_time_ext.py OUT.npz [TABLE.npz]      the automaton, or its product with a total table (fields tab, up, dn, old: the states of the factors)"""
import os
import sys

import numpy as np

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src')]
from gol_density import strips as S  # noqa: E402


def factors():
    """Tables of the automata of one row above and one row below, on the windows of all pairs (x, F(x))."""
    from strip_bf_implicit import all_period_windows
    W = all_period_windows()
    return [np.asarray(S.skeleton_table(S.extension_skeleton(W, 1, d))).astype(np.int64) for d in ('up', 'down')]


def product(*tabs):
    """Reachable product: (table, state of each factor)."""
    num, keys, rows = {(0,) * len(tabs): 0}, [(0,) * len(tabs)], []
    tl = [t.tolist() for t in tabs]
    for k in keys:
        row = []
        for g in range(16):
            q = tuple(t[a][g] for t, a in zip(tl, k))
            if min(q) < 0:
                row.append(-1)
                continue
            if q not in num:
                num[q] = len(keys)
                keys.append(q)
            row.append(num[q])
        rows.append(row)
    return np.array(rows, dtype=np.int64), np.array(keys, dtype=np.int64)


if __name__ == '__main__':
    fs = factors()
    if len(sys.argv) > 2:
        fs.append(np.load(sys.argv[2])['tab'].astype(np.int64))
    tab, keys = product(*fs)
    np.savez_compressed(sys.argv[1], tab=tab.astype(np.int32), up=keys[:, 0], dn=keys[:, 1], old=keys[:, 2] if len(fs) > 2 else np.zeros(len(keys), dtype=np.int64))
    print(f'{len(tab)} states, {(tab < 0).sum()} steps without a continuation')
