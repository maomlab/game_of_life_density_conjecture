"""Checks every forbidden word of a split loop again, with the separate search of search/strip_table_genuine.py (2026-12-25).
usage: python3 search/strip_words_recheck.py LOOPDIR [SECONDS] [PROCESSES]      (LOOPDIR/split*.npz)"""
import glob
import sys
import time
from multiprocessing import Pool

import numpy as np

from strip_table_genuine import ends


def flip(w):
    return tuple(((g & 5) << 1) | ((g >> 1) & 5) for g in w)


def rows(w):
    """The number of rows (1..3) that already cannot be added on one side of the word (3 rows only for short words); 0: not confirmed."""
    for k in (1, 2):
        if ends(w, k) or ends(flip(w), k):
            return k
    return 0


def dead_end(w):
    """True if no 3 further rows (or fewer) fit on one side of the word: no configuration reads it."""
    return rows(w) > 0 or ends(w, 3) or ends(flip(w), 3)


def main():
    words, limit = set(), float(sys.argv[2]) if len(sys.argv) > 2 else 80
    for f in glob.glob(sys.argv[1] + '/split*.npz'):
        z = np.load(f)
        if 'words' in z.files:
            words |= {tuple(int(g) for g in w if g >= 0) for w in z['words']}
    words = sorted({min(w, flip(w)) for w in words if w})
    print(len(words), 'words up to flip, by width', np.bincount([len(w) for w in words]).tolist(), flush=True)
    t0, got, open_ = time.time(), [], []
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 3) as p:
        for w, k in zip(words, p.imap(rows, words, 2)):
            got.append(k)
            if not k:
                open_.append(w)
            if time.time() - t0 > limit:
                p.terminate()
                break
    print(f'checked {len(got)}: one row {got.count(1)}, two rows {got.count(2)}, not confirmed by one or two rows {got.count(0)}')
    print('left for three rows:', open_[:5])


if __name__ == '__main__':
    main()
