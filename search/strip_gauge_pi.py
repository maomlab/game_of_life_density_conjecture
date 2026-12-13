"""B.11 / B.12 gauge test (2026-12-13): the potential density of a certificate on periodic row-pair words.

For a strip certificate with skeleton table `tab` (K x 16) and potentials phi (K x 16), the potential of
a row-pair word u is P(u) = sum_j phi(k_j, u_j) along the run from the start state.  On a periodic word
the run enters a cycle; pi(u) = (phi-sum over the cycle) / (cycle length) is its potential per letter.
A switch between two certificates at a row pair u costs P_1(u) - P_2(u) ~ M (pi_1(u) - pi_2(u)) per
block of width M.  If pi is an affine function of the letter frequencies on the words that occur,
a depth-0 certificate (one phi per letter) can match it, and horizontal switches cost O(1) per block.

Also: runs started at different rotations of u (cuts at different columns) may enter different cycles
(no synchronization); pi then differs between them, and a moving cut costs ~ |delta pi| per letter.

usage: python3 search/strip_gauge_pi.py CERT.npz CLASSES.json DEPTH PMAX"""
import json
import os
import sys
from itertools import product

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def cycle_pi(tab, phi, u, k0=0, maxper=400):
    """pi of the run from state k0 on u^infinity (None if it dies), the cycle length in periods."""
    p = len(u)
    seen = {}
    k, t = k0, 0
    sums = [0.0]
    while True:
        key = k
        if key in seen:
            t0 = seen[key]
            return (sums[t] - sums[t0]) / ((t - t0) * p), t - t0
        seen[key] = t
        s = 0.0
        for g in u:
            if k < 0:
                return None, None
            s += phi[k, g]
            k = tab[k, g]
        if k < 0:
            return None, None
        sums.append(sums[-1] + s)
        t += 1
        if t > maxper:
            return None, None


def main(cert, classes, depth, pmax):
    depth, pmax = int(depth), int(pmax)
    z = np.load(cert)
    phi = z['phiD'] / float(z['D'])
    W = S.window_set('classes:' + classes)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    tab = S.skeleton_table(sk)
    assert tab.shape[0] == phi.shape[0], (tab.shape, phi.shape)
    rows = []
    for p in range(1, pmax + 1):
        nw = 0
        for u in product(range(16), repeat=p):
            # primitive words, least rotation only
            if min(u[i:] + u[:i] for i in range(p)) != u:
                continue
            if any(p % q == 0 and u == u[:q] * (p // q) for q in range(1, p)):
                continue
            pis = []
            for r in range(p):
                pi, per = cycle_pi(tab, phi, u[r:] + u[:r])
                pis.append(pi)
            if all(x is None for x in pis):
                continue
            nw += 1
            f = np.bincount(np.array(u), minlength=16) / p
            ok = [x for x in pis if x is not None]
            rows.append((u, f, min(ok), max(ok), len(ok), p))
        print(f'period {p}: {nw} live primitive words', flush=True)
    F = np.array([r[1] for r in rows])
    y = np.array([0.5 * (r[2] + r[3]) for r in rows])
    spread = np.array([r[3] - r[2] for r in rows])
    print(f'{len(rows)} words; rotations disagree (no synchronization) on {int((spread > 1e-9).sum())}, '
          f'max |delta pi| {spread.max():.4g}', flush=True)
    A = np.hstack([F, np.ones((len(F), 1))])
    coef, res, rk, _ = np.linalg.lstsq(A, y, rcond=None)
    err = A @ coef - y
    print(f'affine fit in letter frequencies: rank {rk}, max |residual| {np.abs(err).max():.4g}, '
          f'rms {np.sqrt((err ** 2).mean()):.4g}; pi range [{y.min():.4g}, {y.max():.4g}]', flush=True)
    worst = np.argsort(-np.abs(err))[:8]
    for i in worst:
        print(f'  u={"".join("%x" % g for g in rows[i][0])} pi={y[i]:.4f} fit={y[i] + err[i]:.4f} '
              f'spread={spread[i]:.4f}', flush=True)


if __name__ == '__main__':
    main(*sys.argv[1:])
