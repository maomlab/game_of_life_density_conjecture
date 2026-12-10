"""S.6c test (2026-12-11): how fast does PDHG find a rounding-ready point once T is known?

With T known (EXACT.npz, unfolded edge indices; a folded row is in T when its representative is), the
eps-interior optimum is a point of  A_T y = b_T,  A_N y <= b_N - EPS  (s = 0 on T, s = EPS off T), a pure
feasibility problem.  Runs restarted PDHG on it (equalities as two inequalities; objective 0; the box of
the folded LP) and reports every MONITOR_EVERY iterations the largest |residual| on T and the smallest
slack off T (unfolded, checked rows), in units of EPS: the point is ready for the exact rounding once the
first is far below the second.
usage: python3 search/strip_eps_knownT.py LP.npz EXACT.npz EPS MAXIT [SNAP_PREFIX]"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
import strip_lp_struct as L  # noqa: E402
from gol_density import pdhg  # noqa: E402

t0 = time.time()
z, Ar, A, P = L.load(sys.argv[1])
Tx = np.load(sys.argv[2])['T']
eps = float(sys.argv[3])
maxit = int(sys.argv[4])
snap = sys.argv[5] if len(sys.argv) > 5 else None
rep, rhs, lo_r, hi_r = z['rep'], z['rhs'], z['lo_r'], z['hi_r']
b = rhs[rep]
m = len(z['checked'])
chk = z['checked'].astype(bool)
inT = np.zeros(len(rhs), dtype=bool)
inT[Tx] = True
Tf = inT[rep]
print(f'folded rows {Ar.shape[0]}: {int(Tf.sum())} in T', flush=True)
fixed = lo_r == hi_r
used = np.zeros(Ar.shape[1], dtype=bool)
used[Ar.indices] = True
fr = np.flatnonzero(~fixed & used)
xfix = np.where(fixed, lo_r, 0.0)
bf = b - Ar @ xfix
Af = Ar[:, fr].tocsr()
rhs2 = np.where(Tf, bf, bf - eps)
M = sp.vstack([Af, -Af[np.flatnonzero(Tf)]]).tocsr()
bb = np.r_[rhs2, -bf[Tf]]
ylo, yhi = lo_r[fr].copy(), hi_r[fr].copy()
ylo[ylo <= -1e3 + 1e-9], yhi[yhi >= 1e3 - 1e-9] = -np.inf, np.inf
op = pdhg.SparseOperator(M, bb, np.zeros(len(fr)))
op.lo = op.torch.as_tensor(ylo, dtype=op.dtype)
op.hi = op.torch.as_tensor(yhi, dtype=op.dtype)
nT = inT[:m] & chk
nN = ~inT[:m] & chk


def full_x(v):
    xr = xfix.copy()
    xr[fr] = v
    return xr


def mon(v, it):
    xr = full_x(v)
    sl = rhs[:m] - A[:m] @ (P @ xr)
    rT = np.abs(sl[nT]).max() / eps
    sN = sl[nN].min() / eps
    print(f'  it {it:7d}  max |T residual| {rT:.2e} eps  min non-T slack {sN:.3f} eps  '
          f'non-T rows below eps/2 {int((sl[nN] < eps / 2).sum())}  ({time.time() - t0:.0f}s)', flush=True)
    if snap:
        np.save(f'{snap}_{it}.npy', xr)


r = pdhg.solve_operator(op, tol=1e-12, max_iter=maxit, log=print, log_every=600.0, monitor=mon,
                        monitor_every=int(os.environ.get('MONITOR_EVERY', '4096')))
print(f'done: kkt {r.kkt:.2e} after {r.iterations} iterations ({r.seconds:.0f}s)', flush=True)
mon(r.y, r.iterations)
