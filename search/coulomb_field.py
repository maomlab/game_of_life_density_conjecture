"""Coulomb-gauge field on random ground states (ROADMAP P.1; OS heur:coulomb, 2026-12-04).

On the n x n torus (28 | n) tiled by independent fair choices of the two 4 x 7 still-life patches
X, Y (companion note, sec. 6), the charge is q = 2 (1_S - 1_D) (zero total: density 1/2).  The
Coulomb-gauge field phi_C = grad u with Laplacian u = q is the linear solution of div phi = q of least
energy.  [OS heur:coulomb] predicts E max_e |phi_C(e)| -> infinity like sqrt(log n), while HB holds
on these still lifes with a bounded field (the still-life rule, capacity 1 per edge in this scale).
So a bounded HB flow must depend non-linearly on q.  Here: max |phi_C| against n, and the same for
the periodic tilings (X only, Y only), which stay bounded.

usage (from search/): python3 coulomb_field.py SMAX [SAMPLES]      (n = 28 s, s = 1..SMAX)"""
import sys

import numpy as np

from discrepancy_ratio import tiles, X, Y


def coulomb_max(A):
    """max over edges of |grad u| where Laplacian u = q on the torus (FFT)."""
    q = 2.0 * ((A == 1).astype(float) - (A == 0).astype(float))   # still lifes: S = live, D = dead
    assert abs(q.sum()) < 1e-9
    R, C = q.shape
    kr = 2 * np.pi * np.fft.fftfreq(R)[:, None]
    kc = 2 * np.pi * np.fft.fftfreq(C)[None, :]
    lap = (2 * np.cos(kr) - 2) + (2 * np.cos(kc) - 2)
    lap[0, 0] = 1.0
    uh = np.fft.fft2(q) / lap
    uh[0, 0] = 0.0
    u = np.real(np.fft.ifft2(uh))
    gr = np.roll(u, -1, 0) - u
    gc = np.roll(u, -1, 1) - u
    return float(max(np.abs(gr).max(), np.abs(gc).max())), float(np.sqrt((gr ** 2 + gc ** 2).mean()))


def field(q):
    R, C = q.shape
    kr = 2 * np.pi * np.fft.fftfreq(R)[:, None]
    kc = 2 * np.pi * np.fft.fftfreq(C)[None, :]
    lap = (2 * np.cos(kr) - 2) + (2 * np.cos(kc) - 2)
    lap[0, 0] = 1.0
    uh = np.fft.fft2(q) / lap
    uh[0, 0] = 0.0
    u = np.real(np.fft.ifft2(uh))
    return np.roll(u, -1, 0) - u, np.roll(u, -1, 1) - u


def random_part_max(A, s):
    """max |phi_C(q) - phi_C(qbar)|, qbar = the periodic average of the two tile charges."""
    q = 2.0 * ((A == 1).astype(float) - (A == 0).astype(float))
    qx = 2.0 * (periodic(X, s).astype(float) * 2 - 1)
    qy = 2.0 * (periodic(Y, s).astype(float) * 2 - 1)
    gr, gc = field(q - (qx + qy) / 2)
    return float(max(np.abs(gr).max(), np.abs(gc).max())), float(np.sqrt((gr ** 2).mean()))


def periodic(pat, s):
    P = np.array([[c == 'S' for c in r] for r in pat], np.uint8)
    return np.tile(P, (7 * s, 4 * s))


def main(smax, samples=8):
    rng = np.random.default_rng(7)
    print(" n     max|phi_C| (mean over samples, min..max)   rms |phi_C|   periodic X / Y max   "
          "mean / sqrt(log n)", flush=True)
    for s in range(1, smax + 1):
        vals, rms, rnd, rsd = [], [], [], []
        for _ in range(samples):
            A, _ = tiles(7 * s, 4 * s, rng)
            m, r = coulomb_max(A)
            vals.append(m)
            rms.append(r)
            a, b = random_part_max(A, s)
            rnd.append(a)
            rsd.append(b)
        n = 28 * s
        px, py = coulomb_max(periodic(X, s))[0], coulomb_max(periodic(Y, s))[0]
        mv = float(np.mean(vals))
        print(f"{n:4d}   {mv:7.3f} ({min(vals):.3f}..{max(vals):.3f})          {np.mean(rms):.3f}"
              f"        {px:.3f} / {py:.3f}        {mv / np.sqrt(np.log(n)):.3f}   random part: max {np.mean(rnd):.4f}, "
              f"sd {np.mean(rsd):.4f}, max/(sd sqrt(2 log n^2)) {np.mean(rnd) / (np.mean(rsd) * np.sqrt(4 * np.log(n))):.3f}", flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]), *(int(x) for x in sys.argv[2:3]))
