"""Maximum-entropy fractional orientations of the density-1/2 ground states, and the linear response
of their multipliers (paper/height_functions_period2, prop:logistic(b); roadmap §6 row 13; 2026-12-01).

On a torus at density 1/2 every saturated orientation has indeg = cap at every cell, so the
maximum-entropy fractional orientation (maximize sum_e H(theta_e) subject to indeg_theta = cap)
has multipliers lambda that are unconstrained in sign, unique up to a constant, with
theta(y -> x) = sigma(lambda_y - lambda_x).  The dual F(lambda) = sum_e log(e^-lx + e^-ly) +
sum_x lambda_x cap_x is convex, and its Hessian is the weighted graph Laplacian with conductances
kappa_e = theta_e (1 - theta_e).  Hence the linear response of lambda to a change of the
capacities is delta lambda = L_kappa^+ delta cap: the Green's function of a periodic elliptic
operator.  If no edge is frozen (kappa > 0 everywhere) it homogenizes to an effective conductivity
matrix sigma_eff > 0 and decays like the 2D Laplacian's Green's function (logarithmic potential,
dipole field ~ 1/r): never quasi-local.  Quasi-locality can only come from slack (cells with
lambda = 0, which ground the potential) or from frozen edges (kappa = 0).

For each cap class: Newton's method on F (lambda_0 = 0), min/max of theta, sigma_eff by the two
corrector problems, and a check of the response decay on a large cover.
usage (from search/): python3 hb_maxent.py"""
import time
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

import hb_ice_entropy as H
import hb_p2_data_rule as D


def torus_edges(R, C):
    idx = np.arange(R * C).reshape(R, C)
    h = np.stack([idx.ravel(), np.roll(idx, -1, 1).ravel()], 1)     # (x, east neighbour)
    v = np.stack([idx.ravel(), np.roll(idx, -1, 0).ravel()], 1)     # (x, south neighbour)
    return h, v


def maxent(cap, iters=200):
    """Multipliers lambda (lambda_0 = 0) and theta_e = P(edge (a, b) points a -> b)."""
    R, C = cap.shape
    n = R * C
    h, v = torus_edges(R, C)
    E = np.concatenate([h, v])
    a, b = E[:, 0], E[:, 1]
    c = cap.ravel().astype(float)
    lam = np.zeros(n)
    for it in range(iters):
        # theta = P(a -> b) = sigma(lam_a - lam_b)
        th = 1.0 / (1.0 + np.exp(-(lam[a] - lam[b])))
        indeg = np.bincount(b, th, n) + np.bincount(a, 1 - th, n)
        g = c - indeg                        # gradient of F
        if np.abs(g).max() < 1e-12:
            break
        k = th * (1 - th)
        Lap = sp.csr_matrix((np.concatenate([k, k, -k, -k]),
                             (np.concatenate([a, b, a, b]), np.concatenate([a, b, b, a]))), shape=(n, n))
        Lr = Lap[1:, 1:].tocsc()
        step = np.zeros(n)
        step[1:] = spla.spsolve(Lr + 1e-14 * sp.identity(n - 1), -g[1:])

        def F(l):
            return np.sum(np.logaddexp(-l[a], -l[b])) + l @ c
        f0, t = F(lam), 1.0
        while F(lam + t * step) > f0 + 1e-4 * t * (g @ step) and t > 1e-12:
            t /= 2
        lam = lam + t * step
    th = 1.0 / (1.0 + np.exp(-(lam[a] - lam[b])))
    return lam.reshape(R, C), th, E, float(np.abs(g).max()), it


def sigma_eff(cap, th, E):
    """Effective conductivity (per cell) of the periodic network with kappa = theta (1 - theta):
    sigma_ij = (1/|T|) sum_e kappa_e (xi_e + grad phi^j_e) (xi_e^i), with correctors phi^j."""
    R, C = cap.shape
    n = R * C
    a, b = E[:, 0], E[:, 1]
    k = th * (1 - th)
    nh = n
    dirs = np.zeros((len(E), 2))
    dirs[:nh, 1] = 1.0                       # horizontal edges: unit step in the column direction
    dirs[nh:, 0] = 1.0                       # vertical edges: unit step in the row direction
    Lap = sp.csr_matrix((np.concatenate([k, k, -k, -k]),
                         (np.concatenate([a, b, a, b]), np.concatenate([a, b, b, a]))), shape=(n, n))
    S = np.zeros((2, 2))
    for j in range(2):
        # minimize sum_e k_e (xi_e + phi_b - phi_a)^2: L phi = div(k xi)
        rhs = np.bincount(a, k * dirs[:, j], n) - np.bincount(b, k * dirs[:, j], n)
        phi = np.zeros(n)
        phi[1:] = spla.spsolve(Lap[1:, 1:].tocsc(), rhs[1:])
        grad = dirs[:, j] + phi[b] - phi[a]
        for i in range(2):
            S[i, j] = np.sum(k * grad * dirs[:, i]) / n
    return S


def dipole_decay(cap, th_small, m=12):
    """Response of lambda on an (mR) x (mC) cover to the dipole delta cap = e_x - e_x', x' next to x:
    |grad delta lambda| at distance r, against the 2D dipole law ~ 1/r^2 for the gradient."""
    R, C = cap.shape
    big = np.tile(cap, (m, m))
    BR, BC = big.shape
    n = BR * BC
    h, v = torus_edges(BR, BC)
    E = np.concatenate([h, v])
    # theta on the cover: periodic copy of the small solution
    ths_h = th_small[:R * C].reshape(R, C); ths_v = th_small[R * C:].reshape(R, C)
    th = np.concatenate([np.tile(ths_h, (m, m)).ravel(), np.tile(ths_v, (m, m)).ravel()])
    k = th * (1 - th)
    a, b = E[:, 0], E[:, 1]
    Lap = sp.csr_matrix((np.concatenate([k, k, -k, -k]),
                         (np.concatenate([a, b, a, b]), np.concatenate([a, b, b, a]))), shape=(n, n))
    x0 = (BR // 2) * BC + BC // 2
    d = np.zeros(n); d[x0] = 1.0; d[x0 + 1] = -1.0
    dl = np.zeros(n)
    dl[1:] = spla.spsolve(Lap[1:, 1:].tocsc(), d[1:])
    dl -= dl.mean()
    gr = np.abs(dl[b] - dl[a])
    ii, jj = np.divmod(a, BC)
    r = np.hypot(ii - BR // 2, jj - BC // 2 - 0.5)
    out = []
    for r0 in (2, 4, 8, 16, 32):
        sel = (r >= r0) & (r < 1.25 * r0) & (r < min(BR, BC) / 2.5)
        if sel.any():
            out.append((r0, float(gr[sel].max())))
    return out


def main():
    t0 = time.time()
    groups = {}
    for A, B in D.configs(30, half_only=True):
        if A.size > 800:
            continue
        cap = H.min_periods(H.caps(A, B))
        if cap.shape[0] > cap.shape[1]:
            cap = cap.T.copy()
        groups.setdefault(H.cap_key(cap), [cap, 0])[1] += 1
    for cap, mult in sorted(groups.values(), key=lambda g: g[0].size):
        R0, C0 = cap.shape
        reps = (max(1, -(-3 // R0)), max(1, -(-3 // C0)))
        capt = np.tile(cap, reps)              # at least 3 x 3 (no loops or double edges)
        lam, th, E, gmax, it = maxent(capt)
        frozen = gmax > 1e-8 or th.min() < 1e-9 or th.max() > 1 - 1e-9
        line = (f"{R0}x{C0} x{mult}: Newton {it} steps, |grad| {gmax:.1e}, theta in [{th.min():.4f}, "
                f"{th.max():.4f}], lambda spread {lam.max() - lam.min():.3f}")
        if frozen:
            print(line + "  -> frozen edges (multipliers diverge), no interior max-entropy point", flush=True)
            continue
        S = sigma_eff(capt, th, E)
        ev = np.linalg.eigvalsh((S + S.T) / 2)
        dec = dipole_decay(capt, th, m=max(2, 48 // max(capt.shape)))
        line += (f"; sigma_eff = [[{S[0, 0]:.4f}, {S[0, 1]:.4f}], [{S[1, 0]:.4f}, {S[1, 1]:.4f}]] "
                 f"(eigenvalues {ev[0]:.4f}, {ev[1]:.4f}); dipole |grad dlambda| at r: "
                 + ", ".join(f"{r}: {g:.1e}" for r, g in dec) + f" ({time.time() - t0:.0f}s)")
        print(line, flush=True)


if __name__ == '__main__':
    main()
