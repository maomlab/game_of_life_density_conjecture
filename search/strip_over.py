"""Lays an automaton over a coarser one: strip_over.py FINE.npz COARSE.npz OUT.npz (COARSE = -: over itself) writes FINE with old = the state of COARSE that every state lies over (what WARM_MU needs), and fails if
COARSE is not a function of FINE's state (2026-12-27, for LEVELS= of strip_letter_loop.py and hpc/tools/levels.sh)."""
import sys

import numpy as np


def over(T, B):
    """The state of B under every state of T that can be reached (-1: none), both read from state 0; AssertionError if there is no such map."""
    cs = np.full(len(T), -1, dtype=np.int64)
    cs[0], todo = 0, np.array([0])
    while len(todo):
        n, m = T[todo], B[cs[todo]]
        q, r = n[n >= 0], m[n >= 0]
        assert (r >= 0).all(), 'the finer automaton reads words that the coarser one rejects'
        new = cs[q] < 0
        cs[q[new]] = r[new]
        assert (cs[q] == r).all(), 'not a refinement'
        todo = np.unique(q[new])
    return cs


if __name__ == '__main__':
    z = dict(np.load(sys.argv[1]))
    T = z['tab'].astype(np.int64)
    z['old'] = (np.arange(len(T)) if sys.argv[2] == '-' else np.maximum(over(T, np.load(sys.argv[2])['tab'].astype(np.int64)), 0)).astype(np.int32)
    np.savez_compressed(sys.argv[3], **z)
