"""Orientation counts per flux class, log-concavity, and the Mahler measure of the spectral curve
(paper/height_functions_period2, experiments E7 and E10; 2026-11-29).

For a ground-state cap array on an R x C torus (R <= 8 after transposing), the column transfer
matrices are split by the direction of the vertical edge crossing the cut between row R-1 and row 0,
and the trace is graded by both flux coordinates:
    Fh = 2 popcount(cut state) - R      (horizontal edges pointing east across the cut before col 0)
    Fv = sum over columns of (2 f - 1)  (f = 1: the vertical edge points south across the row cut).
N(Fh, Fv) = number of saturated orientations with that flux (unweighted), and Nw(Fh, Fv) the
free-fermion weighted count (weight 2 for a rotor with bits (b_W, b_N, b_E, b_S) = (1, 0, 0, 1)).
By Kenyon-Okounkov-Sheffield, Nw are the absolute values of the coefficients of the characteristic
polynomial P(z, w) of the gadget graph (paper thm:dimer, prop:newton), with sign (-1)^(h k) up to
z -> -z, w -> -w and a global sign, where (h, k) = flux / 2 in any integer coordinates.  The Mahler
measure m(P) is invariant under those substitutions, so it is computed from Nw alone, and checked
against the weighted cylinder entropy (the limit (1/n^2) log Z_n = m(P), KOS Thm 3.5).
Log-concavity (q:logconcave): N(v)^2 >= N(v - u) N(v + u) for u in {(2,0), (0,2), (2,2), (2,-2)}.
usage (from search/): python3 hb_flux_counts.py"""
import sys
ARGV = list(sys.argv)
import time
import numpy as np

import hb_ice_entropy as H
import hb_p2_data_rule as D


def column_parts(cc, w2):
    """Dense transfer matrices (T0, T1) of one column, split by f (cut vertical edge), weighted."""
    R = len(cc)
    n = 1 << R
    idx = np.arange(n)
    out = []
    for f in (0, 1):
        T = np.zeros((n, n))
        for s0 in range(n):
            cur = {f: np.eye(1, n, s0).ravel()}      # keyed by p (f fixed)
            for r in range(R):
                bit = 1 << r
                h = (idx >> r) & 1
                nxt = {0: np.zeros(n), 1: np.zeros(n)}
                for p, vec in cur.items():
                    for vr in (0, 1):
                        if r == R - 1 and vr != f:
                            continue
                        hp = h + p + 2 - vr - cc[r]
                        ok = (hp == 0) | (hp == 1)
                        bW, bN, bE, bS = 1 - h, 1 - p, 1 - np.clip(hp, 0, 1), 1 - vr
                        wt = np.where((cc[r] == 2) & (bW == 1) & (bN == 0) & (bE == 0) & (bS == 1), w2, 1.0)
                        tgt = (idx & ~bit) | (np.clip(hp, 0, 1) << r)
                        src = vec * wt * ok
                        nxt[vr] += np.bincount(tgt[ok], weights=src[ok], minlength=n)
                cur = nxt
            T[:, s0] = cur[f]
        out.append(T)
    return out


def flux_counts(cap, w2):
    R, C = cap.shape
    n = 1 << R
    parts = [column_parts(cap[:, c], w2) for c in range(C)]
    npts = 2 * C + 1
    pop = np.array([bin(s).count('1') for s in range(n)])
    N = np.zeros((R + 1, npts))       # [popcount k, Fv index j = (Fv + C)]
    for a in range(npts):
        y = np.exp(2j * np.pi * a / npts)
        M = np.eye(n, dtype=complex)
        for T0, T1 in parts:
            M = (T0 / y + T1 * y) @ M
        d = np.diag(M)
        for k in range(R + 1):
            val = d[pop == k].sum()
            for j in range(npts):
                N[k, j] += (val * y ** (-(j - C))).real / npts
    return np.rint(N).astype(np.int64)


def as_dict(N, R, C):
    return {(2 * k - R, j - C): int(N[k, j]) for k in range(R + 1) for j in range(2 * C + 1) if N[k, j]}


def logconcave(Nd):
    bad = []
    for v, nv in Nd.items():
        for u in ((2, 0), (0, 2), (2, 2), (2, -2)):
            a = Nd.get((v[0] - u[0], v[1] - u[1]), 0); b = Nd.get((v[0] + u[0], v[1] + u[1]), 0)
            if a and b and nv * nv < a * b:
                bad.append((v, u, a, nv, b))
    return bad


def holes(Nd):
    """lattice points (right parity) inside the convex hull of the support that have count 0"""
    pts = np.array(list(Nd))
    if len(pts) < 3 or np.linalg.matrix_rank(pts - pts[0]) < 2:
        return []
    from scipy.spatial import Delaunay
    tri = Delaunay(pts)
    p0 = pts[0]
    out = []
    for x in range(pts[:, 0].min(), pts[:, 0].max() + 1, 2):
        for y in range(pts[:, 1].min(), pts[:, 1].max() + 1, 2):
            if (x - p0[0]) % 2 or (y - p0[1]) % 2:
                continue
            if tri.find_simplex(np.array([[x, y]])) >= 0 and (x, y) not in Nd:
                out.append((x, y))
    return out


def mahler(Nwd, gz=2048, gw=8192):
    """m(P) by quadrature of log|P| on an offset grid of the unit torus (zeros of P there are
    integrable singularities; repeated roots, as in the frozen classes, would defeat root finding).
    P on the grid is a matrix product: (z^h)_{z,h} C_{h,k} (w^k)_{k,w}."""
    pts = list(Nwd)
    h0, k0 = pts[0]
    terms = [((fh - h0) // 2, (fv - k0) // 2, c) for (fh, fv), c in Nwd.items()]
    hs = sorted({t[0] for t in terms}); ks = sorted({t[1] for t in terms})
    if len(hs) == 1 or len(ks) == 1:
        # one-dimensional support (frozen classes): exact factorization, then well-conditioned roots
        import sympy
        x = sympy.Symbol('x')
        var = 1 if len(hs) == 1 else 0
        lo = min(t[var] for t in terms)
        f = sympy.Poly(sum(int(c) * x ** (t[var] - lo) for *t, c in [(h, k, c) for h, k, c in terms]), x)
        lead, facs = f.factor_list()
        tot = float(np.log(abs(float(lead))))
        for g, mult in facs:
            cg = [float(a) for a in g.all_coeffs()]
            tot += mult * (np.log(abs(cg[0])) + sum(np.log(max(1.0, abs(r))) for r in np.roots(cg)))
        return tot
    Cm = np.zeros((len(hs), len(ks)))
    for h, k, c in terms:
        Cm[hs.index(h), ks.index(k)] = c * (-1) ** ((h * k) % 2)
    tz = 2 * np.pi * (np.arange(gz) + 0.5) / gz
    tw = 2 * np.pi * (np.arange(gw) + 0.5) / gw
    Zh = np.exp(1j * np.outer(tz, hs)); Wk = np.exp(1j * np.outer(ks, tw))
    P = Zh @ Cm @ Wk
    return float(np.mean(np.log(np.abs(P))))


def weighted_cyl_entropy(cap, m, w2=2.0, iters=3000):
    """(1/(cells)) log lambda of the weighted transfer matrix on the cylinder of circumference m R."""
    T = np.tile(cap, (m, 1))
    R, C = T.shape
    parts = [column_parts(T[:, c], w2) for c in range(C)]
    v = np.ones(1 << R); v /= v.sum()
    for _ in range(iters):
        w = v
        for T0, T1 in parts:
            w = (T0 + T1) @ w
        s = w.sum()
        new = v + w / s; new /= new.sum()
        if np.abs(new - v).sum() < 1e-13:
            break
        v = new
    w = v
    for T0, T1 in parts:
        w = (T0 + T1) @ w
    return np.log(w.sum() / v.sum()) / (R * C)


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
        if cap.shape == (1, 1):
            cap = np.tile(cap, (2, 2))
        R, C = cap.shape
        if R > 8:
            print(f"{R}x{C} x{mult}: skipped (circumference > 8)")
            continue
        N = as_dict(flux_counts(cap, 1.0), R, C)
        Nw = as_dict(flux_counts(cap, 2.0), R, C)
        tot = sum(N.values())
        brute = H.trace_count(cap) if R <= 6 else None
        lc = logconcave(N); lcw = logconcave(Nw)
        hl = holes(N)
        m = mahler(Nw)
        cyl = [weighted_cyl_entropy(cap, k) for k in (1, 2) if k * R <= 10]
        print(f"{R}x{C} x{mult}: {len(N)} flux classes, total {tot}"
              + (f" (trace check {brute:.0f})" if brute is not None else "")
              + f"; holes {len(hl)}; log-concavity violations {len(lc)} (weighted {len(lcw)}); "
              f"m(P)/cells {m / (R * C):.4f}, weighted cylinder entropy {', '.join(f'{c:.4f}' for c in cyl)} "
              f"({time.time() - t0:.0f}s)", flush=True)
        if lc:
            print("    violations:", lc[:4])
        if len(N) <= 30:
            print("    N:", dict(sorted(N.items())))


if __name__ == '__main__':
    main()
