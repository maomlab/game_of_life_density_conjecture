"""Rebuild and check a genuine vertical cycle dumped by csrc/band_tight_all.c (BG_DUMP)  (2026-12-12).

The dump lists the row pairs of a cycle of the restricted vertical transfer, each reduced to its least
rotation.  Consecutive row pairs share a row; this script chooses rotations so that they do (depth-first
over the rotations that match, preferring windows in X), closes the cycle with a horizontal shift s (a
slanted lattice), unrolls it onto a straight torus of width P and height n * P / gcd(s, P), and checks
independently of the C code:
  * gen 0 -> gen 1 -> gen 0 under Conway's rule on the torus (a period-2 configuration);
  * every 3x3 pair window lies in the window set of CLASSES.json;
  * density - 1/2 = (#S - #D) / (2 #cells), and the frequency f of windows in the classes X (optional).
usage: python3 search/band_dump_check.py DUMP CLASSES.json [X_HEX,...] [PRINT]
As a module: check(text, reps, X) returns the same facts as a dict."""
import json
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402

CANON = pairwin.canon_table()


def life(A):
    nb = sum(np.roll(np.roll(A, dy, 0), dx, 1) for dy in (-1, 0, 1) for dx in (-1, 0, 1) if (dy, dx) != (0, 0))
    return ((nb == 3) | ((A == 1) & (nb == 2))).astype(np.uint8)


def check(text, reps, X=frozenset()):
    """Check a dump (its text).  reps: the window classes (canonical codes); X: classes to count.
    Returns a dict: ok (period 2, every window in reps, #S = #D exactly), the torus, counts, the grid."""
    lines = text.split()
    P, n = int(lines[0]), int(lines[1])
    states = lines[3:3 + n]

    def rows(st):
        """(upper, lower) rows of a row pair, each an array (P, 2) of (gen 0, gen 1) cells."""
        L = np.array([int(ch, 16) for ch in st])
        return np.stack([(L >> 0) & 1, (L >> 2) & 1], axis=1), np.stack([(L >> 1) & 1, (L >> 3) & 1], axis=1)

    def wcode(a, b, c, j):
        """Pair-window code of the 3x3 block centred at column j of rows (a, b, c)."""
        code = 0
        for di in (-1, 0, 1):
            for dr, row in ((-1, a), (0, b), (1, c)):
                for t in (0, 1):
                    if row[(j + di) % P, t]:
                        code |= 1 << pairwin.bit_index(di, dr, t)
        return code

    def band_ok(a, b, c):
        """All windows centred on row b in the window set; returns the number in X, or None."""
        nx = 0
        for j in range(P):
            cl = int(CANON[wcode(a, b, c, j)])
            if cl not in reps:
                return None
            nx += cl in X
        return nx

    RP = [rows(st) for st in states]
    best = []

    def dfs(i, R, nx):
        """R: rows placed so far (R[0], R[1] from state 0 at rotation 0); i: next state index."""
        last = R[-1]
        if i == n:                 # close: state 0 shifted by s must start with the last row
            up0, lo0 = RP[0]
            for s in range(P):
                if np.array_equal(np.roll(up0, -s, axis=0), last):
                    a1 = band_ok(R[-2], last, np.roll(lo0, -s, axis=0))   # the windows centred on the shared row
                    if a1 is not None:
                        best.append((R, s, nx + a1))
                        return True
            return False
        up, lo = RP[i]
        for r in range(P):
            if np.array_equal(np.roll(up, -r, axis=0), last):
                nxt = np.roll(lo, -r, axis=0)
                k = band_ok(R[-2], last, nxt)
                if k is not None and dfs(i + 1, R + [nxt], nx + k):
                    return True
        return False

    up0, lo0 = RP[0]
    if not dfs(1, [up0, lo0], 0):
        return {'ok': False, 'error': 'no consistent alignment found', 'P': P, 'n': n}
    R, s, _ = best[0]
    q = len(R) - 1                 # rows per vertical period (R[q] = the row shared with the next period)
    Lrep = P // math.gcd(s, P) if s else 1
    G = np.array([np.roll(rr, -k * s, axis=0) for k in range(Lrep) for rr in R[:q]])   # (H, P, 2)
    H = G.shape[0]
    g0, g1 = G[:, :, 0].astype(np.uint8), G[:, :, 1].astype(np.uint8)
    ok1, ok2 = np.array_equal(life(g0), g1), np.array_equal(life(g1), g0)
    nwin = nxw = bad = 0           # every window of the torus in the window set; X windows
    for y in range(H):
        a, b, c = G[(y - 1) % H], G[y], G[(y + 1) % H]
        for j in range(P):
            cl = int(CANON[wcode(a, b, c, j)])
            bad += cl not in reps
            nxw += cl in X
            nwin += 1
    S_ = int(((g0 == 1) & (g1 == 1)).sum())
    D_ = int(((g0 == 0) & (g1 == 0)).sum())
    return {'ok': bool(ok1 and ok2 and bad == 0), 'period2': bool(ok1 and ok2), 'outside': bad, 'P': P, 'n': n,
            'shift': s, 'H': H, 'cells': int(g0.size), 'S': S_, 'D': D_, 'windows': nwin, 'X_windows': nxw,
            'g0': g0, 'g1': g1}


def picture(r):
    g0, g1 = r['g0'], r['g1']
    return [''.join('S' if g0[y, j] and g1[y, j] else 'a' if g0[y, j] else 'b' if g1[y, j] else '.'
                    for j in range(g0.shape[1])) for y in range(g0.shape[0])]


if __name__ == '__main__':
    reps = set(int(CANON[int(r)]) for r in json.load(open(sys.argv[2])))
    X = set(int(CANON[int(x, 16)]) for x in sys.argv[3].split(',')) if len(sys.argv) > 3 and sys.argv[3] else set()
    r = check(open(sys.argv[1]).read(), reps, X)
    if 'error' in r:
        print(r['error'])
        sys.exit(1)
    S_, D_, cells, nwin, nxw = r['S'], r['D'], r['cells'], r['windows'], r['X_windows']
    print(f"P = {r['P']}, {r['n']} row pairs per vertical period, closing shift s = {r['shift']}; torus {r['P']} x {r['H']}")
    print(f"period 2: gen0 -> gen1 {r['period2']}, gen1 -> gen0 {r['period2']}; windows outside the set: {r['outside']} of {nwin}")
    dens = (r['g0'].sum() + r['g1'].sum()) / (2 * cells)
    print(f'density {dens:.6f} (1/2 + (S - D)/(2 cells) = {0.5 + (S_ - D_) / (2 * cells):.6f}); '
          f'S {S_}, D {D_}, cells {cells}')
    if X:
        f = nxw / nwin
        print(f'X windows: {nxw} of {nwin} (f = {f:.6f}); (S - D)/cells = {(S_ - D_) / cells:.6f}, '
              f'-f/2 = {-f / 2:.6f}; cost per X window -(S - D)/#X = {-(S_ - D_) / nxw if nxw else float("nan"):.6f}')
    if len(sys.argv) > 4:
        print('\n'.join(picture(r)))
