"""The joint table of two tables of row pairs (2026-12-28, ROADMAP P.6): its states are the pairs that some word reaches when both tables read it from their starts; it rejects what one of them rejects.

It refines both.  So a solved point over the coarse one goes to it unchanged (`old`: the state of the second table under each state, as search/marked_lp.py lift and strip_implicit_lp.py ask), and its
value is at most that of the better one.  A symmetry of both tables is one of the joint table.  Used to go from a solved small table to a merged larger one that does not refine it.

usage: strip_joint_table.py FINE.npz COARSE.npz OUT.npz        OUT: tab, old (state of COARSE), fine (state of FINE).   rejections:FINE.npz as the first table: only what FINE rejects.
In a marked graph (search/marked_sea.py) a letter that the sea's table rejects makes the run forget, so there a table refines another only if both reject the same words: first the coarse one
gets the rejections of the fine one, then it is solved, then the point goes to the joint table."""
import sys

import numpy as np


def joint(A, B, cap=3 * 10 ** 7):
    A, B = np.asarray(A, dtype=np.int64), np.asarray(B, dtype=np.int64)
    n, codes, front = len(B), [np.zeros(1, dtype=np.int64)], np.zeros(1, dtype=np.int64)
    seen = front
    while len(front):                                        # by the length of the shortest word, so the start stays state 0
        a, b = A[front // n], B[front % n]
        front = np.setdiff1d((a * n + b)[(a >= 0) & (b >= 0)], seen)
        seen = np.union1d(seen, front)
        codes.append(front)
        assert len(seen) < cap, 'too many pairs of states'
    codes = np.concatenate(codes)
    o = np.argsort(codes)
    a, b = A[codes // n], B[codes % n]
    tab = np.where((a >= 0) & (b >= 0), o[np.minimum(np.searchsorted(codes[o], a * n + b), len(o) - 1)], -1)
    return dict(tab=tab.astype(np.int32), old=(codes % n).astype(np.int32), fine=(codes // n).astype(np.int32))


def rejections(tab):
    """the smallest automaton that rejects what the table rejects: states with the same rejected words are one (the class of every state, its table)"""
    t, c, n = np.asarray(tab, dtype=np.int64), np.zeros(len(tab), dtype=np.int64), 1
    while True:
        k = np.where(t >= 0, c[np.maximum(t, 0)], -1)
        _, at, new = np.unique(np.concatenate([c[:, None], k], axis=1), axis=0, return_index=True, return_inverse=True)
        c = new.ravel()
        if len(at) == n:
            break
        n = len(at)
    r = np.empty(n, dtype=np.int64)                          # the class of the start is number 0
    r[c[0]], rest = 0, np.arange(n) != c[0]
    r[rest] = np.arange(1, n)
    small = np.where(t[at] >= 0, r[c[np.maximum(t[at], 0)]], -1)
    out = np.empty_like(small)
    out[r] = small
    return r[c], out.astype(np.int32)


def main():
    fine, coarse, out = sys.argv[1:4]
    if fine.startswith('rejections:'):
        W = rejections(np.load(fine[11:])['tab'])[1]
        J = joint(W, np.load(coarse)['tab'])
        np.savez(out, **J)
        return print(f'{len(J["tab"])} states over {len(W)} classes of rejected words and {J["old"].max() + 1}')
    J = joint(np.load(fine)['tab'], np.load(coarse)['tab'])
    np.savez(out, **J)
    print(f'{len(J["tab"])} states over {J["fine"].max() + 1} and {J["old"].max() + 1}')


if __name__ == '__main__':
    main()
