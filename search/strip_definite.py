"""Is a skeleton table definite: does the state depend on the last L letters only (from every state, not only from the start)?  (2026-12-27, [AP] A.3)

States with equal transition rows are merged, again and again (a step that is rejected counts as a target of its own).  One class is left exactly when the table is total and definite, and
the number of rounds is then L (Perles, Rabin, Shamir).  A definite table has no separate sea ([AP] prop:definite).
usage: strip_definite.py TABLE.npz ...        rows are compared by two random 64-bit hashes"""
import sys
import time

import numpy as np


def rounds(tab, limit=200):
    """(number of classes after every round, the classes at the end)"""
    tab = np.asarray(tab)
    rng = np.random.default_rng(1)
    w = rng.integers(1, 1 << 63, size=(2, tab.shape[1]), dtype=np.uint64) | np.uint64(1)
    val = rng.integers(1, 1 << 63, size=(2, len(tab) + 1), dtype=np.uint64)      # a random number per class; the last one stands for "rejected"
    c, sizes = np.arange(len(tab), dtype=np.int64), [len(tab)]
    while len(sizes) <= limit:
        h = np.zeros((2, len(tab)), dtype=np.uint64)
        for g in range(tab.shape[1]):
            t = np.where(tab[:, g] >= 0, c[tab[:, g]], len(tab))
            for i in range(2):
                h[i] = (h[i] ^ (h[i] >> np.uint64(29))) * w[i, g] + val[i][t]
        c = np.unique(h[0] ^ (h[1] << np.uint64(1)), return_inverse=True)[1]
        sizes.append(int(c.max()) + 1)
        if sizes[-1] == sizes[-2] or sizes[-1] == 1:
            break
    return sizes, c


if __name__ == '__main__':
    for f in sys.argv[1:]:
        t0 = time.time()
        T = np.load(f)['tab']
        s, _ = rounds(T)
        gone = int((T < 0).sum())
        print(f'{f}: {T.shape[0]} states x {T.shape[1]} letters, {gone} rejected steps; ' + (f'definite, L = {len(s) - 1}' if s[-1] == 1 else f'NOT definite: {s[-1]} classes stay apart after {len(s) - 1} rounds')
              + f'; classes per round {s[1:8]} ... ({time.time() - t0:.0f}s)', flush=True)
