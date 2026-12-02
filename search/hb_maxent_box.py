"""Maximum-entropy multipliers in boxes of density-1/2 ground states (paper/height_functions_period2,
prop:logistic(b), rem:maxentresponse; roadmap §6 row 13, the open part; 2026-12-02).

In an n x n box B cut from a ground state, the constraints are indeg_theta <= cap (cells near the
border lose edges, so they have slack).  The multipliers minimize the convex dual
F(lambda) = sum_e log(e^-la + e^-lb) + sum_x lambda_x cap_x over lambda >= 0, and lambda_x = 0 at
every cell with slack.  The linear response to a change of capacities in the interior is the Green's
function of the conductance Laplacian (kappa = theta (1 - theta)) on the active set {lambda > 0},
grounded at the cells with genuine slack (computed here by re-solving, since the interior cells
with lambda = 0 are tight).  Questions: where is the slack (only near the border, or
also inside)?  Does the response of the multipliers to an interior dipole decay exponentially
(screening) or like a power of the distance?
usage (from search/): python3 hb_maxent_box.py"""
import time
import numpy as np
from scipy.optimize import minimize

import hb_ice_entropy as H
import hb_p2_data_rule as D


def box_edges(n):
    idx = np.arange(n * n).reshape(n, n)
    h = np.stack([idx[:, :-1].ravel(), idx[:, 1:].ravel()], 1)
    v = np.stack([idx[:-1, :].ravel(), idx[1:, :].ravel()], 1)
    return np.concatenate([h, v])


def maxent_box(cap, l0=None):
    n = cap.shape[0]
    E = box_edges(n)
    a, b = E[:, 0], E[:, 1]
    c = cap.ravel().astype(float)
    N = n * n

    def fg(l):
        f = np.sum(np.logaddexp(-l[a], -l[b])) + l @ c
        th = 1.0 / (1.0 + np.exp(-(l[a] - l[b])))           # P(a -> b)
        indeg = np.bincount(b, th, N) + np.bincount(a, 1 - th, N)
        return f, c - indeg
    r = minimize(fg, np.ones(N) if l0 is None else l0, jac=True, method='L-BFGS-B',
                 bounds=[(0, None)] * N,
                 options=dict(maxiter=100000, maxfun=200000, gtol=1e-13, ftol=1e-16, maxcor=30))
    lam = r.x
    th = 1.0 / (1.0 + np.exp(-(lam[a] - lam[b])))
    indeg = np.bincount(b, th, N) + np.bincount(a, 1 - th, N)
    viol = float(np.maximum(indeg - c, 0).max())
    return lam.reshape(n, n), th, E, (c - indeg).reshape(n, n), viol


def response(cap, lam, src, snk, eps=0.1):
    """(lambda(cap + eps (e_src - e_snk)) - lambda(cap)) / eps, by re-solving (warm start).  The
    linearization grounded at the cells with lambda = 0 is wrong here: in the interior those cells
    are tight (the periodic minima of the torus multipliers), and lambda may rise there."""
    d = np.zeros(cap.size); d[src] = eps; d[snk] = -eps
    lam2 = maxent_box(cap + d.reshape(cap.shape), lam.ravel())[0]
    return (lam2 - lam).ravel() / eps


def torus_offset(cap0, lam, n):
    """max - min of (box lambda - torus lambda) on the central half of the box: 0 iff the box
    multipliers are the torus multipliers plus a constant there."""
    import hb_maxent as T
    R0, C0 = cap0.shape
    reps = (max(1, -(-3 // R0)), max(1, -(-3 // C0)))
    lt = T.maxent(np.tile(cap0, reps))[0]
    Rt, Ct = lt.shape
    ref = np.tile(lt, (n // Rt + 2, n // Ct + 2))[:n, :n]
    q = slice(n // 4, 3 * n // 4)
    diff = (lam - ref)[q, q]
    return float(diff.max() - diff.min())


def main(sizes=(16, 32, 64)):
    t0 = time.time()
    groups = {}
    for A, B in D.configs(30, half_only=True):
        if A.size > 800:
            continue
        cap = H.min_periods(H.caps(A, B))
        groups.setdefault(H.cap_key(cap), [cap, 0])[1] += 1
    for cap0, mult in sorted(groups.values(), key=lambda g: g[0].size):
        R0, C0 = cap0.shape
        for n in sizes:
            cap = np.tile(cap0, (-(-n // R0), -(-n // C0)))[:n, :n]
            lam, th, E, slack, viol = maxent_box(cap)
            active = lam > 1e-7
            depth = np.minimum.reduce(np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
                                      + [n - 1 - g for g in np.meshgrid(np.arange(n), np.arange(n), indexing='ij')])
            sl = slack > 1e-5                    # genuine slack (lambda = 0 can also occur at tight cells)
            inner_slack = int((sl & (depth >= 3)).sum())
            far = int(depth[sl].max()) if sl.any() else -1
            frozen = float(min(th.min(), 1 - th.max()))
            mid = (n // 2) * n + n // 2
            dl = response(cap, lam, mid, mid + 1)
            frozen_class = frozen < 1e-2 and lam.max() > 5
            off = None if frozen_class else torus_offset(cap0, lam, n)
            ii, jj = np.divmod(np.arange(n * n), n)
            r = np.hypot(ii - n // 2, jj - n // 2 - 0.5)
            prof = []
            for r0 in (2, 4, 8, 16):
                sel = (r >= r0) & (r < 1.25 * r0) & (depth.ravel() > 0)
                if sel.any() and r0 < n / 2.5:
                    prof.append(f"{r0}: {np.abs(dl[sel]).max():.1e}")
            print(f"{R0}x{C0} x{mult} box {n}: max violation {viol:.1e}, lambda max {lam.max():.2f} "
                  f"(centre {lam[n // 2, n // 2]:.2f}), lambda = 0 at {int((~active).sum())}, "
                  f"slack at {int(sl.sum())} cells (total {slack[sl].sum():.1f}, deepest at depth {far}, "
                  f"{inner_slack} at depth >= 3), min theta {frozen:.1e}; "
                  + (f"interior = torus multipliers + const to {off:.0e}; " if off is not None else "") +
                  f"dipole |dlambda| at r: " + ", ".join(prof) + f" ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main()
