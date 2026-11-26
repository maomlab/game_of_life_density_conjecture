"""Do isolation deaths cost density in the thin LP? (ROADMAP, track S, conjecture S1.)

S1: in every density-1/2 configuration every rotor cell dies of overcrowding, never of isolation.
Quantitative form: density <= 1/2 - c * (frequency of rotor cells dying of isolation).  The window
version: the coupled thin LP of the full sector (every admissible window), 3 x k, with the objective
density + lam * iso, where iso is the frequency of windows whose centre is a rotor cell with <= 1
live neighbour in the generation where it is alive.  If the value does not move for some lam > 0,
the densest pseudo-measures avoid isolation deaths at a positive price (shadow price >= lam).
The script finds the largest such lam (the price of isolation at that window) by bisection.
usage (from search/): python3 iso_price.py KMAX [KMIN]"""
import sys
import os
import time
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin                                    # noqa: E402
from gol_density.thin import words as W, lp as L, solve as S     # noqa: E402


def iso_table():
    codes = np.arange(1 << 18)
    bit = lambda i, j, t: (codes >> pairwin.bit_index(i, j, t)) & 1
    n = [sum(bit(i, j, t) for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j) for t in (0, 1)]
    c0, c1 = bit(0, 0, 0), bit(0, 0, 1)
    return ((c0 == 1) & (c1 == 0) & (n[0] <= 1)) | ((c0 == 0) & (c1 == 1) & (n[1] <= 1))


def centre_iso(x, k, iso):
    wc = W.word_window_codes(x, 3)[:, :, 0]
    if k % 2:
        return iso[wc[:, (k - 3) // 2]].astype(float)
    return (iso[wc[:, k // 2 - 2]].astype(float) + iso[wc[:, k // 2 - 1]]) / 2


def run(k, tol=float(os.environ.get("TOL", 1e-3))):
    """Value of the full-sector LP, then the largest lam (to tol) at which it does not move."""
    iso = iso_table()
    t0 = time.time()
    T = W.row_triples(3, W.Sector("full", pairwin.admissible_table()))
    lp = L.build_lp(3, k, T, rot=True)
    base_val = lp.val.copy()
    ic = centre_iso(lp.x, k, iso)
    A = lp.matrix()

    def value(lam):
        lp.val = base_val + lam * ic
        sol = S.solve(lp, "ipm", A=A)
        return sol.value, float(sol.mu @ ic)

    v0, m0 = value(0.0)
    print(f"3x{k} full: {v0:.9f}, isolation frequency of the optimum {m0:.1e}; {lp.N} rows ({time.time() - t0:.0f}s)", flush=True)
    lo, hi = 0.0, 1.0
    while value(hi)[0] <= v0 + 1e-8:
        lo, hi = hi, 2 * hi
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if value(mid)[0] <= v0 + 1e-8:
            lo = mid
        else:
            hi = mid
    v, m = value(hi)
    print(f"3x{k}: the value stays {v0:.9f} for lam <= {lo:.4f}; at lam = {hi:.4f} it is {v:.9f} "
          f"(isolation frequency {m:.3f}) ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    kmax = int(sys.argv[1])
    kmin = int(sys.argv[2]) if len(sys.argv) > 2 else kmax
    for k in range(kmin, kmax + 1):
        run(k)
