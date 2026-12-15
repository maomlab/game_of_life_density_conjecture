"""S.6c: the three-phase first-order solve of a folded centre LP (2026-12-11), for the A3 certificate.

solve(Ar, b, lo, hi) returns a folded point at which the implicit equalities T of {Ar y <= b, lo <= y <= hi}
are tight (|residual| ~ 1e-12) and every other row has slack >= EPS, ready for the exact rounding
(strip_g3_exact), using restarted PDHG only (GPU when there is one; nothing of the LP's size goes
through scipy's LP machinery):

  phase 1  the eps-interior LP  min sum max(t - b, -EPS) over t = Ar y <= b  (pdhg row_eps: no slack
           variables) for N1 iterations: a rough point x.
  phase 2  C = {rows with slack < THETA * EPS at x}.  The eps-interior LP on the rows C alone (EPS2),
           by PDHG to KKT TOL2, has exactly T as its tight set when C contains T (removing rows only
           removes implicit equalities, and every implicit equality has a dual certificate supported
           on T).  T^ = {rows of C with slack < EPS2 / 2}.  Row generation (2026-12-11): the rows with
           slack < THETA * EPS at phase 2's point join C and phase 2 is redone, until that point is
           rounding-ready on every row (then it is returned, at scale EPS2) or CG_MAX rounds.
  phase 3  A_T y = b_T, A_N y <= b_N - EPS (pdhg row_eq), from x, to KKT TOL3.  If C missed part of T
           this is infeasible and PDHG does not converge in MAXIT3: phase 1 continues for N1 more
           iterations (warm) and phases 2-3 are redone, up to N1_MAX.
On D2 and union I (35x larger): N1 = 8 192, phase 2 ~25 k iterations on 3-40 % of the rows, phase 3
~4.5 k iterations; exact in round 0 both times.  With row generation, from N1 = 2 048: D2 in 4 phase 2
rounds, union I in 2 (exact in round 0); phase 3 is not needed.

usage (test on a dumped folded LP): python3 search/strip_eps3.py LP.npz OUT_x.npy"""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pdhg  # noqa: E402


def _box(lo, hi):
    lo, hi = lo.copy(), hi.copy()
    lo[lo <= -1e3 + 1e-9], hi[hi >= 1e3 - 1e-9] = -np.inf, np.inf
    return lo, hi


def solve(Ar, b, lo_r, hi_r, eps=1e-4, theta=100.0, eps2=1e-5, n1=8192, n1_max=65536, tol2=1e-9,
          maxit2=500000, tol3=1e-12, maxit3=50000, cg_max=8, log=print, device=None):
    t0 = time.time()
    maxit2 = int(os.environ.get('EPS3_MAXIT2', maxit2))     # (2026-12-15) for tests of the iteration-limit path
    lg = lambda msg: log(f'[eps3 {time.time() - t0:7.0f}s] {msg}')  # noqa: E731
    Ar = Ar.tocsr()
    mr, nred = Ar.shape
    fixed = lo_r == hi_r
    used = np.zeros(nred, dtype=bool)
    used[Ar.indices] = True
    fr = np.flatnonzero(~fixed & used)
    xfix = np.where(fixed, lo_r, 0.0)
    bf = np.asarray(b, dtype=np.float64) - Ar @ xfix
    Afr = Ar[:, fr].tocsr()
    ylo, yhi = _box(lo_r[fr], hi_r[fr])
    # EPS3_LEAN=1[:CHUNK] forces the lean storage (automatic above 2^26 nonzeros), to test it on small LPs
    lean_env = os.environ.get('EPS3_LEAN')
    kw = {} if not lean_env else dict(lean=True, chunk=int(lean_env.split(':')[1]) if ':' in lean_env else 1 << 27)
    op = pdhg.SparseOperator(Afr, bf, np.zeros(len(fr)), device=device, **kw)
    torch = op.torch
    b1 = op.b
    lo_t = torch.as_tensor(ylo, dtype=op.dtype, device=op.dev0)
    hi_t = torch.as_tensor(yhi, dtype=op.dtype, device=op.dev0)
    lg(f'{mr} folded rows, {len(fr)} free columns, {Afr.nnz} nonzeros; storage {op._r.dtype} / {op._v.dtype}')
    y1 = mu1 = None
    om1 = eta1 = None
    it1 = 0
    C = np.zeros(0, dtype=np.int64)
    kkt_prev = float('inf')
    while it1 < n1_max:
        # ---- phase 1 (continued)
        op.reset_scaling()
        op.b, op.row_eps, op.row_eq, op.lo, op.hi = b1, float(eps), None, lo_t, hi_t
        r1 = pdhg.solve_operator(op, tol=1e-14, max_iter=it1 + n1, y0=y1, mu0=mu1, omega0=om1, eta0=eta1,
                                 it0=it1, log=lambda m_: lg('phase 1' + m_), log_every=900.0)
        y1, mu1, om1, eta1, it1 = r1.y, r1.mu, r1.omega, r1.eta, r1.iterations
        sr = bf - Afr @ y1
        lg(f'phase 1: {it1} iterations, KKT {r1.kkt:.2e}; {int((sr < theta * eps).sum())} rows with slack < {theta:g} eps '
           f'(min slack {sr.min():.1e})')
        # (2026-12-15) EPS3_STOP_SLACK=s: give up when phase 1 shows no eta = 0 point, i.e. after two or more
        # chunks the min slack is still below -s and the KKT error did not halve (unit 163: KKT 2.1e2 -> 7.4e2,
        # min slack -0.12 -> -0.20; feasible runs at the same point: KKT ~2 -> ~0.2, min slack ~-1e-2 -> ~-1e-3)
        stop_ = os.environ.get('EPS3_STOP_SLACK')
        if stop_ and it1 >= 2 * n1 and sr.min() < -float(stop_) and r1.kkt > 0.5 * kkt_prev:
            raise RuntimeError(f'eps3 stop: no eta = 0 point (phase 1 after {it1} iterations: min slack '
                               f'{sr.min():.2e} < -{stop_}, KKT {kkt_prev:.2e} -> {r1.kkt:.2e})')
        kkt_prev = r1.kkt
        # ---- phase 2, with row generation (2026-12-11).  Phase 2 sees only the rows C, so its point can
        # violate rows outside C: A3 (unit 96, round 0) had T^ tight to 6e-10 eps2 but min slack off T^
        # -32 249 eps2; those rows hold part of T, and phase 3 (on T^) then diverges.  So the rows with slack
        # < THETA EPS at phase 2's point join C and phase 2 is redone from that point, until the point is
        # rounding-ready on every row, no row joins, or CG_MAX rounds.  C is kept across phase 1 rounds.
        # (A trust region instead, boxing the columns shared with rows outside C, stalls on D2.)
        y2 = np.array(y1, dtype=np.float64, copy=True)
        s_c = sr
        for rnd in range(cg_max):
            Cn = np.setdiff1d(np.flatnonzero(s_c < theta * eps), C)
            if rnd and not len(Cn):
                break
            C = np.union1d(C, Cn)
            AC = Afr[C]
            cnt_C = np.bincount(AC.indices, minlength=len(fr))
            cols = np.flatnonzero(cnt_C > 0)
            A2 = AC[:, cols].tocsr()
            b2 = bf[C] - AC[:, np.flatnonzero(cnt_C == 0)] @ y2[cnt_C == 0]
            op2 = pdhg.SparseOperator(A2, b2, np.zeros(len(cols)), device=device, **kw)
            op2.row_eps = float(eps2)
            op2.lo = torch.as_tensor(ylo[cols], dtype=op2.dtype, device=op2.dev0)
            op2.hi = torch.as_tensor(yhi[cols], dtype=op2.dtype, device=op2.dev0)
            r2 = pdhg.solve_operator(op2, tol=tol2, max_iter=maxit2, y0=y2[cols],
                                     log=lambda m_: lg('phase 2' + m_), log_every=900.0)
            s2 = b2 - A2 @ r2.y
            del op2
            Tf = np.zeros(mr, dtype=bool)
            Tf[C[s2 < eps2 / 2]] = True
            band = int(((s2 > eps2 / 10) & (s2 < 0.99 * eps2)).sum())
            lg(f'phase 2 (round {rnd}): {r2.iterations} iterations, KKT {r2.kkt:.2e} on {len(C)} rows '
               f'(+{len(Cn)}) x {len(cols)} columns; T^ {int(Tf.sum())} rows, band {band}, min slack {s2.min():.1e}')
            if not r2.converged:
                # (2026-12-15) the iteration limit with a clean split (unit 168: KKT ~1e-7 against tol2 1e-9,
                # band 0, min slack -1e-15 on C, three rounds in a row): test the point on every row anyway.
                # Safe: strip_g3_exact solves T^ exactly and checks every row exactly; a wrong T^ fails there.
                rt_u = float(os.environ.get('EPS3_UNCONVERGED_RT', '0.05'))
                if rt_u > 0 and band == 0:
                    y2u = y2.copy()
                    y2u[cols] = r2.y
                    s_u = bf - Afr @ y2u
                    rT2 = float(np.abs(s_u[Tf]).max()) / eps2 if Tf.any() else 0.0
                    sN2 = float(s_u[~Tf].min()) / eps2
                    lg(f'phase 2 point (iteration limit, band 0) on all rows: max |T^ residual| {rT2:.2e} eps2, '
                       f'min slack off T^ {sN2:.3f} eps2')
                    if rT2 < rt_u and sN2 > 0.9:
                        x = xfix.copy()
                        x[fr] = y2u
                        return x, Tf, dict(it1=it1, it2=r2.iterations, it3=0, C=len(C), T=int(Tf.sum()), eps=eps2,
                                           rounds2=rnd + 1, seconds=time.time() - t0, unconverged=True)
                break
            # phase 2's point, checked in float64 on every row.  If T^ is tight and every other row has
            # slack >= 0.9 eps2, it is rounding-ready at scale eps2.
            y2[cols] = r2.y
            s_c = bf - Afr @ y2
            rT2 = float(np.abs(s_c[Tf]).max()) / eps2 if Tf.any() else 0.0
            sN2 = float(s_c[~Tf].min()) / eps2
            lg(f'phase 2 point on all rows: max |T^ residual| {rT2:.2e} eps2, min slack off T^ {sN2:.3f} eps2')
            if rT2 < 1e-3 and sN2 > 0.9:
                x = xfix.copy()
                x[fr] = y2
                return x, Tf, dict(it1=it1, it2=r2.iterations, it3=0, C=len(C), T=int(Tf.sum()), eps=eps2,
                                   rounds2=rnd + 1, seconds=time.time() - t0)
        # ---- phase 3: not on a lean (chunked) operator.  At A3 scale an iteration costs 0.18 s, and phase 3
        # diverged in all four rounds of unit 96 (KKT rising to ~5 over 50 000 iterations, 2.5 h each): T^
        # missed part of T.  Row generation plus more phase 1 is the cheaper route there.
        if op._chunk < op._v.shape[0] and not os.environ.get('EPS3_PHASE3'):
            lg(f'phase 3 skipped (lean operator); phase 1 continues ({it1} -> {it1 + n1})')
            continue
        op.reset_scaling()
        op.b = [torch.as_tensor(np.where(Tf, bf, bf - eps), dtype=op.dtype, device=op.dev0)]
        op.row_eps, op.row_eq = None, torch.as_tensor(Tf, device=op.dev0)
        r3 = pdhg.solve_operator(op, tol=tol3, max_iter=maxit3, y0=y1, log=lambda m_: lg('phase 3' + m_),
                                 log_every=900.0)
        s3 = bf - Afr @ r3.y
        rT = float(np.abs(s3[Tf]).max()) / eps if Tf.any() else 0.0
        sN = float(s3[~Tf].min()) / eps
        lg(f'phase 3: {r3.iterations} iterations, KKT {r3.kkt:.2e}; max |T^ residual| {rT:.2e} eps, '
           f'min slack off T^ {sN:.3f} eps')
        if r3.converged and rT < 1e-3 and sN > 0.9:
            x = xfix.copy()
            x[fr] = r3.y
            return x, Tf, dict(it1=it1, it2=r2.iterations, it3=r3.iterations, C=len(C), T=int(Tf.sum()), eps=eps,
                               seconds=time.time() - t0)
        lg(f'phase 3 did not converge: C probably misses part of T; phase 1 continues ({it1} -> {it1 + n1})')
    raise RuntimeError(f'eps3: no rounding-ready point after {it1} phase 1 iterations')


if __name__ == '__main__':
    sys.path.insert(0, os.path.dirname(__file__))
    import strip_lp_struct as L
    z, Ar, A, P = L.load(sys.argv[1])
    x, Tf, info = solve(Ar, z['rhs'][z['rep']], z['lo_r'], z['hi_r'], n1=int(os.environ.get('N1', '8192')),
                        theta=float(os.environ.get('THETA', '100')), log=lambda m_: print(m_, flush=True))
    print(info, flush=True)
    np.save(sys.argv[2], x)
