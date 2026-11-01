"""Is the period-2 obstruction already present on genuine extremal orbits?

A certificate of value exactly 1/2 on a pair window W is tight at every window position of every
period-2 orbit of density exactly 1/2 (sum the certificate inequality over one spatial period:
the transfers telescope to 0 and the density terms to 0, so every term is 0).  Tightness is a
linear system in the transfer tables (one unknown per table entry, transfers e1, e2 with maximal
supports):

    g(P) + h1[R(P)] - h1[L(P)] + h2[U(P)] - h2[D(P)] = 0    for every pattern P in T,

where g(P) = (P0(o) + P1(o))/2 - 1/2 and T is the set of W-patterns of the density-1/2 cycles of
period 1 or 2 on tori with at most 32 cells (HALF lines of torus/cycles.c), in all 8 orientations
and both phase orders.  If the system is inconsistent, no certificate on W reaches 1/2, and the
obstruction is a conflict among genuine orbits (a signed, shift-consistent combination of their
patterns with non-zero charge); if it is consistent, the excess of c(W) over 1/2 comes from
patterns that occur in no density-1/2 orbit.  In graph terms: with one transfer the system is a
potential problem on a graph (consistent iff every cycle has zero charge); with two it is the
same question for a 2-complex.

usage: [CYL=3,4,5] python3 p2_coboundary.py COLS ROWS [MAXN]      (run from search/)
CYL adds the density-1/2 orbits of the w-cylinders (critical graphs, p2_critical.py)."""
import glob
import os
import re
import sys
import time
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import lsqr


def orbits(maxn=32, periods=(1, 2)):
    seen = set()
    for f in sorted(glob.glob('torus/phases_*.log')):
        for line in open(f):
            if not line.startswith('HALF'):
                continue
            f5 = re.findall(r'=(\d+)', line)
            if len(f5) != 5:              # one line in the logs is garbled by interleaved output
                continue
            a, b, s, p, x = (int(v) for v in f5)
            if p in periods and a * b <= maxn and (a, b, s, x) not in seen:
                seen.add((a, b, s, x))
                yield a, b, s, x


def unfold(a, b, s, x, M):
    """M x M piece of the periodic configuration: cell (i, j) is bit j*a+i, (i, j) ~ (i+s, j+b) ~ (i+a, j)."""
    j = np.arange(M)[:, None]; i = np.arange(M)[None, :]
    q = j // b
    jj = j - q * b
    ii = (i - q * s) % a
    return ((x >> (jj * a + ii)) & 1).astype(np.uint8)


def life(Z):
    n = sum(np.roll(np.roll(Z, dj, 0), di, 1) for dj in (-1, 0, 1) for di in (-1, 0, 1)) - Z
    return ((n == 3) | ((Z == 1) & (n == 2))).astype(np.uint8)


def offsets(cols, rows):
    """Window cell offsets (dx, dy) in (row, column) order, and their 8 images under D4."""
    cells = [(c - cols // 2, r - rows // 2) for r in range(rows) for c in range(cols)]
    syms = []
    for k in range(4):
        for fl in (1, -1):
            out = []
            for dx, dy in cells:
                ex, ey = dx * fl, dy
                for _ in range(k):
                    ex, ey = -ey, ex
                out.append((ex, ey))
            syms.append(np.array(out))
    return syms


def patterns(cols, rows, maxn):
    """Unique window patterns, as a (n, 2*rows*cols) uint8 array (layer, row, column), over
    every position of a fundamental domain, all 8 orientations and both phase orders."""
    M, o = 48, 8
    syms = offsets(cols, rows)
    out, cnt = [], 0
    for a, b, s, x in orbits(maxn):
        Z0 = unfold(a, b, s, x, M)
        Z1 = life(Z0)                     # correct away from the border of the M x M piece
        vy, vx = np.mgrid[0:b, 0:a]
        vy = vy.ravel() + o; vx = vx.ravel() + o
        for Za, Zb in ((Z0, Z1), (Z1, Z0)):
            for off in syms:
                yy = vy[:, None] + off[None, :, 1]; xx = vx[:, None] + off[None, :, 0]
                out.append(np.concatenate([Za[yy, xx], Zb[yy, xx]], axis=1))
        cnt += 1
        if len(out) > 4000:
            out = [np.unique(np.concatenate(out), axis=0)]
    return np.unique(np.concatenate(out), axis=0), cnt


def key(P, rows, cols, rsel, csel):
    """Integer key of the sub-pattern on rows rsel x columns csel, both layers."""
    idx = [t * rows * cols + r * cols + c for t in (0, 1) for r in rsel for c in csel]
    sub = P[:, idx]
    return np.packbits(sub, axis=1, bitorder='little').view(np.uint8)


def keyid(*arrs):
    allk = np.concatenate(arrs)
    _, inv = np.unique(allk, axis=0, return_inverse=True)
    inv = inv.ravel()
    out, o = [], 0
    for a_ in arrs:
        out.append(inv[o:o + len(a_)]); o += len(a_)
    return out, inv.max() + 1


def system(P, rows, cols):
    n = len(P)
    oc, orow = cols // 2, rows // 2
    g = 0.5 * (P[:, orow * cols + oc].astype(float) + P[:, rows * cols + orow * cols + oc]) - 0.5
    (L, R), n1 = keyid(key(P, rows, cols, range(rows), range(cols - 1)),
                       key(P, rows, cols, range(rows), range(1, cols)))
    (D, U), n2 = keyid(key(P, rows, cols, range(rows - 1), range(cols)),
                       key(P, rows, cols, range(1, rows), range(cols)))
    r = np.arange(n)
    A = sp.csr_matrix((np.concatenate([np.ones(n), -np.ones(n), np.ones(n), -np.ones(n)]),
                       (np.concatenate([r, r, r, r]), np.concatenate([R, L, n1 + U, n1 + D]))),
                      shape=(n, n1 + n2))
    return A, g


if __name__ == '__main__':
    cols, rows = int(sys.argv[1]), int(sys.argv[2])
    maxn = int(sys.argv[3]) if len(sys.argv) > 3 else 32
    t0 = time.time()
    P, norb = patterns(cols, rows, maxn)
    if os.environ.get('CYL'):                 # add the density-1/2 orbits of the w-cylinders
        from p2_critical import cyl_patterns
        wl = [int(v) for v in os.environ['CYL'].split(',')]
        P = np.unique(np.concatenate([P, cyl_patterns(cols, rows, wl)]), axis=0)
        maxn = f"{maxn}+cyl{os.environ['CYL']}"
    A, g = system(P, rows, cols)
    sol = lsqr(A, -g, atol=1e-14, btol=1e-14, iter_lim=200000)
    x = sol[0]; res = A @ x + g
    print(f"{cols}x{rows} pair window, {norb} orbits on tori <= {maxn}: {A.shape[0]} patterns, {A.shape[1]} unknowns, "
          f"residual {np.linalg.norm(res):.3e} (max {np.abs(res).max():.3e}), "
          f"charge-weighted |res|^2/|g|^2 {np.dot(res, res) / max(np.dot(g, g), 1e-300):.3e} "
          f"({time.time() - t0:.0f}s)", flush=True)
    np.save(f'logs/cob_{cols}x{rows}_{maxn}.npy', res)
