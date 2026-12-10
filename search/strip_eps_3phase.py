"""S.6c three-phase certificate (2026-12-11), from a rough eps-interior PDHG point to an exact certificate.

  phase 1  (strip_eps_interior.py box:..., SNAP=prefix): a rough point x of the eps-interior LP, folded.
  phase 2  C = {folded rows with slack < THETA eps at x}; the eps-interior LP on the rows C alone (eps2,
           PHASE2 method, default the IPM).  Removing rows only removes implicit equalities, and each
           implicit equality is certified by a dual combination supported on T, so if C contains T the
           tight set of this small LP is exactly T.  T^ = {rows of C with slack < eps2 / 2}.
  phase 3  with T^ known, the eps-interior optimum solves the feasibility problem
           A_T y = b_T,  A_N y <= b_N - eps;  restarted PDHG on it from x (objective 0, box of the
           folded LP).  If C missed part of T this system is infeasible and PDHG stalls (larger THETA).
  round    T^ = {unfolded slack < eps / 2} at the phase 3 point; exact rounding and the exact check
           (strip_g3_exact), K from KSKEL.
On D2 from the 8 192-iteration snapshot: phase 2 (26 623 rows) 26 s, phase 3 9 k iterations (41 s);
the full eps-LP needs 112 k iterations.
usage: KSKEL=K python3 search/strip_eps_3phase.py LP.npz X.npy EPS THETA EPS2 MAXIT3 OUT.npz [EXACT.npz]"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
import strip_lp_struct as L  # noqa: E402
from gol_density import pdhg  # noqa: E402
from gol_density import strips as S  # noqa: E402


def main(lp, xpath, eps, theta, eps2, maxit3, out, exact=None):
    t0 = time.time()
    z, Ar, A, P = L.load(lp)
    rep, rhs, lo_r, hi_r = z['rep'], z['rhs'], z['lo_r'], z['hi_r']
    b = rhs[rep]
    mr, nred = Ar.shape
    m = len(z['checked'])
    chk = z['checked'].astype(bool)
    inT = None
    if exact:
        inT_all = np.zeros(len(rhs), dtype=bool)
        inT_all[np.load(exact)['T']] = True
        inT = inT_all[:m]
    x = np.load(xpath)
    sr = b - Ar @ x
    # ---- phase 2
    C = np.flatnonzero(sr < theta * eps)
    AC = Ar[C]
    cc = np.zeros(nred, dtype=bool)
    cc[AC.indices] = True
    cc &= lo_r < hi_r
    free, fixed = np.flatnonzero(cc), np.flatnonzero(~cc)
    Af = AC[:, free].tocsr()
    bC = b[C] - AC[:, fixed] @ x[fixed]
    mC = len(C)
    meth2 = os.environ.get('PHASE2', 'highspy-ipm')
    if meth2.startswith('rbox'):
        # phase 2 by PDHG too (A3: C is ~10^7 rows): the eps term as a row function, to KKT TOL
        p2 = meth2.split(':')
        y2lo, y2hi = lo_r[free].copy(), hi_r[free].copy()
        y2lo[y2lo <= -1e3 + 1e-9], y2hi[y2hi >= 1e3 - 1e-9] = -np.inf, np.inf
        op2 = pdhg.SparseOperator(Af, bC, np.zeros(len(free)))
        op2.row_eps = op2.torch.full((mC,), eps2, dtype=op2.dtype)
        op2.lo = op2.torch.as_tensor(y2lo, dtype=op2.dtype)
        op2.hi = op2.torch.as_tensor(y2hi, dtype=op2.dtype)

        def mon2(v, it):
            s_ = bC - Af @ v
            print(f'  phase 2 it {it:7d}: T^ {int((s_ < eps2 / 2).sum())}, band '
                  f'{int(((s_ > eps2 / 10) & (s_ < 0.99 * eps2)).sum())}, min slack {s_.min():.1e} '
                  f'({time.time() - t0:.0f}s)', flush=True)
        r2 = pdhg.solve_operator(op2, tol=float(p2[1]) if len(p2) > 1 else 1e-9,
                                 max_iter=int(p2[2]) if len(p2) > 2 else 500000, y0=x[free], log=print,
                                 log_every=600.0, monitor=mon2, monitor_every=8192)
        res = type('R', (), dict(message=f'pdhg kkt {r2.kkt:.1e} after {r2.iterations} iterations', x=r2.y))()
    else:
        A2 = sp.hstack([Af, sp.identity(mC, format='csr')]).tocsr()
        res = S._linprog(np.r_[np.zeros(len(free)), -np.ones(mC)], A2, bC, np.r_[lo_r[free], np.zeros(mC)],
                         np.r_[hi_r[free], np.full(mC, eps2)], meth2)
    s2 = bC - Af @ np.asarray(res.x)[:len(free)]
    Tf = np.zeros(mr, dtype=bool)
    Tf[C[s2 < eps2 / 2]] = True
    band = int(((s2 > eps2 / 10) & (s2 < 0.99 * eps2)).sum())
    print(f'phase 2: |C| {mC} of {mr} folded rows (slack < {theta:g} eps at x; min {sr.min():.1e}); '
          f'{len(free)} free columns; {res.message}; T^ {int(Tf.sum())} folded rows, band {band} '
          f'({time.time() - t0:.0f}s)', flush=True)
    if inT is not None:
        Tu = inT_all[rep]
        print(f'  against the exact T (folded): T^ minus T {int((Tf & ~Tu).sum())}, T minus T^ {int((Tu & ~Tf).sum())}',
              flush=True)
    if os.environ.get('PHASE2_ONLY'):
        np.save(out.replace('.npz', '_T2.npy'), Tf)
        return
    # ---- phase 3
    fixed_ = lo_r == hi_r
    used = np.zeros(nred, dtype=bool)
    used[Ar.indices] = True
    fr = np.flatnonzero(~fixed_ & used)
    xfix = np.where(fixed_, lo_r, 0.0)
    bf = b - Ar @ xfix
    Afr = Ar[:, fr].tocsr()
    ylo, yhi = lo_r[fr].copy(), hi_r[fr].copy()
    ylo[ylo <= -1e3 + 1e-9], yhi[yhi >= 1e3 - 1e-9] = -np.inf, np.inf
    if os.environ.get('DUP_EQ'):      # equalities as two inequality rows (the first version)
        M = sp.vstack([Afr, -Afr[np.flatnonzero(Tf)]]).tocsr()
        op = pdhg.SparseOperator(M, np.r_[np.where(Tf, bf, bf - eps), -bf[Tf]], np.zeros(len(fr)))
    else:                             # equality rows with a free dual (pdhg row_eq)
        op = pdhg.SparseOperator(Afr, np.where(Tf, bf, bf - eps), np.zeros(len(fr)))
        op.row_eq = op.torch.as_tensor(Tf)
    op.lo = op.torch.as_tensor(ylo, dtype=op.dtype)
    op.hi = op.torch.as_tensor(yhi, dtype=op.dtype)
    nT_ = Tf
    state = {}

    def full_x(v):
        xr = xfix.copy()
        xr[fr] = v
        return xr

    def mon(v, it):
        sl = bf - Afr @ v
        rT = np.abs(sl[nT_]).max() / eps if nT_.any() else 0.0
        sN = sl[~nT_].min() / eps
        state['ready'] = rT < 1e-3 and sN > 0.9
        print(f'  phase 3 it {it:7d}: max |T^ residual| {rT:.2e} eps, min slack off T^ {sN:.3f} eps '
              f'({time.time() - t0:.0f}s)', flush=True)

    x0 = x[fr]
    r = pdhg.solve_operator(op, tol=float(os.environ.get('TOL3', '1e-12')), max_iter=maxit3, y0=x0, log=print,
                            log_every=600.0, monitor=mon, monitor_every=int(os.environ.get('MONITOR_EVERY', '2048')))
    print(f'phase 3: kkt {r.kkt:.2e} after {r.iterations} iterations ({r.seconds:.0f}s)', flush=True)
    mon(r.y, r.iterations)
    x3 = full_x(r.y)
    np.save(out.replace('.npz', '_x3.npy'), x3)
    # ---- round
    xf = P @ x3
    sl = rhs[:m] - A[:m] @ xf
    That = chk & (sl < eps / 2)
    print(f'unfolded: |T^| {int(That.sum())}; min slack off T^ {sl[chk & ~That].min():.3e}; '
          f'max |slack| on T^ {np.abs(sl[That]).max():.2e}', flush=True)
    if inT is not None:
        print(f'  against the exact T: T^ minus T {int((That & ~inT).sum())}, T minus T^ {int((inT & chk & ~That).sum())}',
              flush=True)
    lo_f, hi_f = z['lo'], z['hi']
    usedf = np.zeros(A.shape[1], dtype=bool)
    usedf[A[np.flatnonzero(z['keep'])].indices] = True
    xf[~usedf] = 0.5 * (lo_f + hi_f)[~usedf]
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
    main(a[0], a[1], float(a[2]), float(a[3]), float(a[4]), int(a[5]), a[6], *(a[7:8]))
