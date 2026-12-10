"""S.6c prototype (2026-12-10): the tight set from an eps-interior LP instead of the analytic centre.

On a folded centre LP dumped by strip_group_cert.py (DUMP_LP=...):  maximize sum_e s_e subject to
A_r y + s <= b, 0 <= s_e <= EPS.  If some feasible point has slack >= EPS on every row outside the tight
set T (the centre has min non-T slack ~1e-5 on D2), the optimum has s_e = EPS exactly off T and 0 on T,
so T^ = {slack < EPS / 2} at ANY optimal point: a vertex, a first-order (PDHG) point or an IPM point all
identify T.  This is what makes a first-order solver usable for the A3 LP (S.6c), where the analytic
centre (IPM) is out of reach.

Reports T^ against the exact certificate's T (edges of the product, restricted to the checked rows).
usage: python3 search/strip_eps_interior.py LP.npz EXACT.npz [EPS] [METHOD (highspy-ipm | pdhg:TOL:MAXIT:v | highspy-pdlp)]"""
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import strips as S  # noqa: E402
import strip_lp_struct as L  # noqa: E402

t0 = time.time()
z, Ar, A, P = L.load(sys.argv[1])
T_exact = np.load(sys.argv[2])['T']
eps = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-6
method = sys.argv[4] if len(sys.argv) > 4 else 'highspy-ipm'
rep, rhs, lo_r, hi_r = z['rep'], z['rhs'], z['lo_r'], z['hi_r']
b = rhs[rep]
mr, nred = Ar.shape
# (SCALED=1) s = EPS s' with s' in [0, 1]: the objective sum s' is O(rows), which first-order methods need
sc = eps if os.environ.get('SCALED') else 1.0
A2 = sp.hstack([Ar, sc * sp.identity(mr, format='csr')]).tocsr()
c = np.concatenate([np.zeros(nred), -np.ones(mr)])
lo = np.concatenate([lo_r, np.zeros(mr)])
hi = np.concatenate([hi_r, np.full(mr, eps / sc)])
print(f'folded LP {mr} rows, {nred} columns; eps-interior LP {A2.shape} eps {eps:g}, {method}', flush=True)
res = S._linprog(c, A2, b, lo, hi, method)
print(f'solve: {res.message} ({time.time() - t0:.0f}s)', flush=True)
x = P @ np.asarray(res.x)[:nred]
m = len(z['checked'])
sl = rhs[:m] - A[:m] @ x
chk = z['checked'].astype(bool)
inT = np.zeros(m, dtype=bool)
inT[T_exact] = True
s_ = sl[chk]
print('slack on checked edges: min %.2e; counts below 1e-12, 1e-9, eps/10, eps/2, eps*0.99: %s of %d'
      % (s_.min(), [int((s_ < t).sum()) for t in (1e-12, 1e-9, eps / 10, eps / 2, eps * 0.99)], len(s_)), flush=True)
That = chk & (sl < eps / 2)
print(f'|T^| {int(That.sum())}; |T exact| {int((inT & chk).sum())}; T^ minus T {int((That & ~inT).sum())}; '
      f'T minus T^ {int((inT & chk & ~That).sum())}', flush=True)
mid = chk & (sl > eps / 10) & (sl < eps * 0.99)
print(f'rows with slack strictly between eps/10 and eps: {int(mid.sum())} (0 means a clean split)', flush=True)
if len(sys.argv) > 5:
    # (OUT.npz) round exactly on T^ as strip_group_cert.py does (search/strip_g3_exact.py), K from KSKEL
    out = sys.argv[5]
    lo_f, hi_f = z['lo'], z['hi']
    used = np.zeros(A.shape[1], dtype=bool)
    used[A[np.flatnonzero(z['keep'])].indices] = True
    x[~used] = 0.5 * (lo_f + hi_f)[~used]
    o_h, o_phi, o_psi, n = int(z['o_h']), int(z['o_phi']), int(z['o_psi']), int(z['nverts'])
    K = int(os.environ['KSKEL'])
    kp, kq = z['keys_phi'], z['keys_psi']
    phi = np.zeros((K, 16))
    phi[kp // 16, kp % 16] = x[o_phi:o_psi]
    psi = np.zeros(K)
    psi[kq] = x[o_psi:]
    dual = np.where(That, 1.0, 0.0)
    np.savez_compressed(out, phi=phi, psi=psi, h=x[o_h:o_h + n], dual=dual, eta=0.0, C=0.0, src=z['src'], dst=z['dst'],
                        kind=z['kind'], k=z['k'], kk=z['kk'], c=z['c'], chi=z['chi'], nverts=n)
    import strip_g3_exact
    strip_g3_exact.main(out, 'exact', 0.5, 25)
