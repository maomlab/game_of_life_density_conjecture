"""B.2 / [BS conj:thin] (2026-12-12): every period-<=2 configuration on an R x C torus, by brute force;
how many have no pair window in a class set (default: the 165 certified classes), the densest such
configuration, and the classes those configurations use.

A configuration with no window in the set Y is an "outside phase": its classes are in core_d(W) for
every depth d (its rows read cycles of the product graph), and the defect-only product of any class
set containing them has cycles at every depth.

usage: python3 search/sector_avoiding_tori.py R C [CLASSES.json]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
CAN = pairwin.canon_table()


def life(A):          # A: (n, R, C) uint8, toroidal
    n = sum(np.roll(np.roll(A, i, 1), j, 2) for i in (-1, 0, 1) for j in (-1, 0, 1) if (i, j) != (0, 0))
    return ((n == 3) | ((A == 1) & (n == 2))).astype(np.uint8)


def codes(A, B):
    out = np.zeros(A.shape, dtype=np.int64)
    for (i, j, t) in pairwin.PAIR:
        src = A if t == 0 else B
        out |= np.roll(src, (-j, -i), axis=(1, 2)).astype(np.int64) << pairwin.bit_index(i, j, t)
    return out


def main():
    R, C = int(sys.argv[1]), int(sys.argv[2])
    cf = sys.argv[3] if len(sys.argv) > 3 else os.path.join(ROOT, 'runs/strip-eps3-A3x3/union_A3x3_eps3_classes.json')
    Y = np.zeros(len(CAN), dtype=bool)
    Y[[int(CAN[int(c)]) for c in json.load(open(cf))]] = True
    inY = Y[CAN]
    N = R * C
    t0 = time.time()
    nosc, found, best, used = 0, 0, None, set()
    bits = (1 << np.arange(N, dtype=np.int64))
    CH = 1 << 20
    for s in range(0, 1 << N, CH):
        x = np.arange(s, min(s + CH, 1 << N), dtype=np.int64)
        A = ((x[:, None] & bits) != 0).astype(np.uint8).reshape(-1, R, C)
        B = life(A)
        ok = (life(B) == A).all(axis=(1, 2))
        if not ok.any():
            continue
        A, B = A[ok], B[ok]
        nosc += len(A)
        cc = codes(A, B)
        avoid = ~inY[cc].any(axis=(1, 2))
        if avoid.any():
            found += int(avoid.sum())
            used |= set(int(c) for c in np.unique(CAN[cc[avoid]]))
            d = (A[avoid].sum(axis=(1, 2)) + B[avoid].sum(axis=(1, 2))) / (2 * N)
            i = int(np.argmax(d))
            if best is None or d[i] > best[0]:
                best = (float(d[i]), A[avoid][i].copy(), B[avoid][i].copy())
    print(f'{R}x{C}: {nosc} period<=2 configurations (with translates), {found} with no window in the '
          f'{int(Y.sum())} classes, using {len(used)} classes ({time.time() - t0:.0f}s)')
    if best:
        print(f'  densest: {best[0]:.4f} (S stator, X gen-0 only, Y gen-1 only)')
        for r in range(R):
            print('  ' + ''.join('S' if best[1][r, c] and best[2][r, c] else 'X' if best[1][r, c]
                                 else 'Y' if best[2][r, c] else '.' for c in range(C)))
        print('  classes: ' + ' '.join(hex(c) for c in sorted(used)))


if __name__ == '__main__':
    main()
