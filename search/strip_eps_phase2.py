"""S.6c two-phase tight set (2026-12-11): a rough first-order point, then an exact small LP.

Removing rows from {A y <= b} can only remove implicit equalities, and every implicit equality is
certified by a non-negative dual combination supported on T itself (y^T A = 0, y^T b = 0, y > 0 on the
row).  So for any row set C containing T, the implicit equalities of {A_C y <= b_C} are exactly T.

Phase 1 (strip_eps_interior.py box:..., SNAP=prefix) gives a folded point x whose slack is small on T.
Phase 2 (here): C = {folded rows with slack < THETA * EPS at x}; the eps-interior LP on the rows C alone,
with every column used by C kept in the trust box [x - DELTA, x + DELTA] (so rows outside C, which have
slack >= THETA * EPS at x, keep a positive slack), by the IPM; T^ = {slack < EPS2 / 2}.  Reports T^
against the exact T, the minimum slack of every row at the new point, and with OUT.npz rounds exactly
(strip_g3_exact, K from KSKEL) as strip_eps_interior.py does.

usage: python3 search/strip_eps_phase2.py LP.npz EXACT.npz X.npy EPS THETA EPS2 DELTA [OUT.npz]"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
import strip_lp_struct as L  # noqa: E402


def main(lp, exact, xpath, eps, theta, eps2, delta, out=None):
    t0 = time.time()
    z, Ar, A, P = L.load(lp)
    rep, rhs, lo_r, hi_r = z['rep'], z['rhs'], z['lo_r'], z['hi_r']
    b = rhs[rep]
    x = np.load(xpath)
    sr = b - Ar @ x
    C = np.flatnonzero(sr < theta * eps)
    # columns: h and letter (phi / psi) columns, from the first unfolded column of each folded one
    Pc = P.tocsc()
    first = np.full(Ar.shape[1], -1)
    nzc = np.diff(Pc.indptr) > 0
    first[nzc] = Pc.indices[Pc.indptr[:-1][nzc]]
    o_h, n = int(z['o_h']), int(z['nverts'])
    ish = (first >= o_h) & (first < o_h + n)
    cc = np.zeros(Ar.shape[1], dtype=bool)
    cc[Ar[C].indices] = True
    cc &= lo_r < hi_r
    if os.environ.get('BOUNDARY', '1') == '1':
        # (phase 2'') the rows outside C through a free h column of C join the LP as plain rows; every
        # other column stays at x, and the letters of C move by at most DELTA, so a row outside the LP
        # keeps slack >= theta eps - DELTA * (its letter coefficients)
        Ac = Ar.tocsc()
        Bh = np.zeros(Ar.shape[0], dtype=bool)
        Bh[Ac[:, np.flatnonzero(cc & ish)].indices] = True
        Bh[C] = False
        R = np.r_[C, np.flatnonzero(Bh)]
    else:
        R = C
    free = np.flatnonzero(cc)
    fixed = np.flatnonzero(~cc)
    AR = Ar[R]
    print(f'phase 1 point: folded min slack {sr.min():.2e}; |C| = {len(C)} of {Ar.shape[0]} rows '
          f'(slack < {theta:g} eps), LP rows {len(R)}, {len(free)} free columns ({int((cc & ish).sum())} h) '
          f'({time.time() - t0:.0f}s)', flush=True)
    Af = AR[:, free].tocsr()
    bf = b[R] - AR[:, fixed] @ x[fixed]
    isphi = ~ish[free]
    d = np.where(isphi, delta, np.inf)
    lo = np.maximum(lo_r[free], x[free] - d)
    hi = np.minimum(hi_r[free], x[free] + d)
    print(f'trust box +-{delta:g} on {int(isphi.sum())} letter columns; {int((~isphi).sum())} h columns free', flush=True)
    C = R
    mC = len(C)
    A2 = sp.hstack([Af, sp.identity(mC, format='csr')]).tocsr()
    c = np.r_[np.zeros(len(free)), -np.ones(mC)]
    res = S._linprog(c, A2, bf, np.r_[lo, np.zeros(mC)], np.r_[hi, np.full(mC, eps2)],
                     os.environ.get('METHOD', 'highspy-ipm'))
    print(f'phase 2 LP ({mC} rows, {len(free)} + {mC} columns): {res.message} ({time.time() - t0:.0f}s)', flush=True)
    xn = x.copy()
    xn[free] = np.asarray(res.x)[:len(free)]
    sn = b - Ar @ xn
    outC = np.ones(Ar.shape[0], dtype=bool)
    outC[C] = False
    print(f'new point: min folded slack on C {sn[C].min():.2e}, outside C {sn[outC].min():.2e}; '
          f'max |move| {np.abs(xn - x).max():.2e}', flush=True)
    xf = P @ xn
    m = len(z['checked'])
    sl = rhs[:m] - A[:m] @ xf
    chk = z['checked'].astype(bool)
    inT = np.zeros(m, dtype=bool)
    inT[np.load(exact)['T']] = True
    # C on the unfolded rows: the phase 1 point is symmetric, so an orbit's rows share its slack
    Cu = (rhs[:m] - A[:m] @ (P @ x)) < theta * eps
    if os.environ.get('BOUNDARY', '1') == '1':     # every row is feasible at the new point: T^ over all rows
        Cu[:] = True
    print(f'unfolded checked rows in C: {int((Cu & chk).sum())}; T exact inside C: {int((Cu & inT).sum())} '
          f'of {int(inT.sum())}', flush=True)
    That = chk & Cu & (sl < eps2 / 2)
    mid = chk & Cu & (sl > eps2 / 10) & (sl < eps2 * 0.99)
    print(f'|T^| {int(That.sum())}; |T exact| {int((inT & chk).sum())}; T^ minus T {int((That & ~inT).sum())}; '
          f'T minus T^ {int((inT & chk & ~That).sum())}; band (eps2/10, eps2) {int(mid.sum())}; '
          f'min checked slack on C {sl[chk & Cu].min():.2e}', flush=True)
    if out:
        lo_f, hi_f = z['lo'], z['hi']
        used = np.zeros(A.shape[1], dtype=bool)
        used[A[np.flatnonzero(z['keep'])].indices] = True
        xf[~used] = 0.5 * (lo_f + hi_f)[~used]
        o_h, o_phi, o_psi, n = int(z['o_h']), int(z['o_phi']), int(z['o_psi']), int(z['nverts'])
        K = int(os.environ['KSKEL'])
        kp, kq = z['keys_phi'], z['keys_psi']
        phi = np.zeros((K, 16))
        phi[kp // 16, kp % 16] = xf[o_phi:o_psi]
        psi = np.zeros(K)
        psi[kq] = xf[o_psi:]
        np.savez_compressed(out, phi=phi, psi=psi, h=xf[o_h:o_h + n], dual=np.where(That, 1.0, 0.0), eta=0.0, C=0.0,
                            src=z['src'], dst=z['dst'], kind=z['kind'], k=z['k'], kk=z['kk'], c=z['c'], chi=z['chi'],
                            nverts=n)
        import strip_g3_exact
        strip_g3_exact.main(out, 'exact', 0.5, 25)


if __name__ == '__main__':
    a = sys.argv[1:]
    main(a[0], a[1], a[2], *(float(v) for v in a[3:7]), *(a[7:8]))
