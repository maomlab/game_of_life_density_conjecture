"""Brute-force cross-check of csrc/hb_qstrip.c (Q-local HB in strips; 2026-12-02).

For Q inside the w x L box (L rows, w columns) and every configuration of both generations on the
(L + 2) x (w + 2) box around it, with the period-2 rule imposed only at the cells of Q: the largest
value of a * 2 (#S - #D)(Q) - b * |dQ|.  hb_qstrip prints the best value over walks of at most L + 1
transitions after pass L + 1; the two must agree.
ROTOR=1: only sets Q containing a rotor (compare with ROTOR=1 hb_qstrip).
usage (from search/): [ROTOR=1] python3 hb_qstrip_check.py w L a b"""
import itertools
import os
import sys
import numpy as np


def best(w, L, a, b):
    H, Wd = L + 2, w + 2
    n = 2 * H * Wd
    bits = np.arange(1 << n, dtype=np.int64) if n <= 26 else None
    assert bits is not None, "box too large"
    cell = lambda t, i, j: (bits >> (t * H * Wd + i * Wd + j)) & 1
    out = -10 ** 9
    qcells = [(i, j) for i in range(1, L + 1) for j in range(1, w + 1)]
    for qm in range(1 << len(qcells)):
        Q = {qcells[k] for k in range(len(qcells)) if (qm >> k) & 1}
        ok = np.ones(len(bits), dtype=bool)
        val = np.zeros(len(bits), dtype=np.int64)
        for (i, j) in Q:
            A, B = cell(0, i, j), cell(1, i, j)
            na = sum(cell(0, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj)
            nb = sum(cell(1, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj)
            la = (na == 3) | ((A == 1) & (na == 2)); lb = (nb == 3) | ((B == 1) & (nb == 2))
            ok &= (la == B) & (lb == A)
            val += a * 2 * ((A & B) - ((1 - A) & (1 - B)))
        cut = sum(1 for (i, j) in Q for (di, dj) in ((0, 1), (0, -1), (1, 0), (-1, 0)) if (i + di, j + dj) not in Q)
        if os.environ.get('ROTOR') == '1':
            rot = np.zeros(len(bits), dtype=bool)
            for (i, j) in Q:
                rot |= cell(0, i, j) != cell(1, i, j)
            ok &= rot
        if ok.any():
            out = max(out, int(val[ok].max()) - b * cut)
    return out


if __name__ == '__main__':
    w, L, a, b = map(int, sys.argv[1:5])
    print(f"w = {w}, L = {L}, a = {a}, b = {b}: best value {best(w, L, a, b)}")
