"""Follow-up to strip_exact_zero.py: from a saved LP solution (npz with phi, psi), try many rational
grids quickly (vectorized Bellman-Ford at eta = 0), then a simplex vertex at eta = 0 with
rationalized coordinates.  usage: python3 search/strip_exact_zero_followup.py NAME DEPTH IN.npz [METHOD]
(METHOD other than highspy-simplex skips the grids, e.g. highspy-ipmx: IPM then crossover)"""
import os
import sys
import time
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402


def attempt(W, sk, P, phi, psi, Q, t0, label):
    cert = S.StripCert(0.0, 0.0, phi, psi, None, None, P, label)
    try:
        Fm = S.lean_form(W, sk, cert, denom=int(Q), eta_override=0, max_sweeps=3000)
    except ValueError as e:
        print(f'  {label}: {e} ({time.time() - t0:.0f}s)', flush=True)
        return None
    ok = S.check_lean_form(W, sk, Fm)
    print(f'  {label}: EXACT certificate with eta = 0, C = {Fraction(Fm["C"], int(Q))}; Edges check {ok} '
          f'({time.time() - t0:.0f}s)', flush=True)
    return Fm


def main(name, depth, inp, method='highspy-simplex'):
    t0 = time.time()
    W = S.window_set(name)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    P = S.build_product(W, sk)
    print(f'{name} depth {depth}: K={sk.K} edges={len(P.edges)} ({time.time() - t0:.0f}s)', flush=True)
    z = np.load(inp)
    grids = () if method != 'highspy-simplex' else None
    for Q in (grids if grids is not None else  (1, 2, 3, 4, 6, 8, 12, 16, 24, 48, 60, 120, 240, 720, 2520, 5040, 1 << 12, 1 << 16, 1 << 20, 1 << 24)):
        phi, psi = np.round(z['phi'] * Q) / Q, np.round(z['psi'] * Q) / Q
        if attempt(W, sk, P, phi, psi, Q, t0, f'IPM point on grid 1/{Q}'):
            np.savez_compressed(inp.replace('.npz', f'_exact_Q{Q}.npz'), phi=phi, psi=psi, Q=Q)
            return
    print('re-solving at eta = 0 by simplex (a vertex)', flush=True)
    c2 = S.solve(W, sk, eta=0.0, product=P, method=method)
    np.savez_compressed(inp.replace('.npz', f'_vertex_{method}.npz'), phi=c2.phi, psi=c2.psi, C=c2.C)
    print(f'  simplex: status {c2.status}, C = {c2.C} ({time.time() - t0:.0f}s)', flush=True)
    for maxden in (1, 2, 3, 4, 6, 8, 12, 24, 60, 120, 840, 2520, 27720):
        fr = [Fraction(float(x)).limit_denominator(maxden) for x in np.concatenate([c2.phi.ravel(), c2.psi])]
        Q = 1
        for v in fr:
            Q = Q * v.denominator // int(np.gcd(Q, v.denominator))
        phi = np.array([float(v) for v in fr[:c2.phi.size]]).reshape(c2.phi.shape)
        psi = np.array([float(v) for v in fr[c2.phi.size:]])
        if attempt(W, sk, P, phi, psi, Q, t0, f'vertex, max denominator {maxden} (common {Q})'):
            np.savez_compressed(inp.replace('.npz', f'_exact_vertex_den{maxden}.npz'), phi=phi, psi=psi, Q=Q)
            return
    print('no exact eta = 0 certificate found', flush=True)


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), sys.argv[3], *(sys.argv[4:5]))
