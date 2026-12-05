"""Exact eta = 0 certificate for the 69-class sector with extension depth d (ROADMAP 1.1, 2026-12-04).

Builds the extension automata (up and down, depth d) on the window set, solves the uncoupled strip LP,
saves phi/psi, and then tries to certify eta = 0 *exactly*: phi and psi are rationalized (common
denominator Q), and integer Bellman-Ford over the whole reachable product (strips.lean_form with
eta forced to 0) must converge -- i.e. no cycle has positive excess -- after which the four
conditions of StripRegular.Edges are checked independently (strips.check_lean_form).  Success is a
regular certificate of density <= 1/2 for every configuration whose windows lie in the sector, at
all widths (the sector theorem for this window set).
usage (from the repository root): python3 search/strip_exact_zero.py NAME DEPTH OUT.npz"""
import os
import sys
import time
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402


def main(name, depth, out):
    t0 = time.time()
    W = S.window_set(name)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    P = S.build_product(W, sk)
    print(f'{name} depth {depth}: K={sk.K} edges={len(P.edges)} ({time.time() - t0:.0f}s)', flush=True)
    c = S.solve(W, sk, product=P, method='highspy-ipm')
    np.savez_compressed(out, phi=c.phi, psi=c.psi, eta=c.eta, C=c.C)
    ev = S.verify_exact(c, (), 1 << 30)
    print(f'LP eta {c.eta:.3e}; verify_exact (2^-30 grid) eta = {ev} = {float(ev):.3e} ({time.time() - t0:.0f}s)',
          flush=True)
    for Q in (1, 2, 3, 4, 6, 12, 24, 60, 120, 840, 2520, 1 << 10, 1 << 16, 1 << 20):
        cert = S.StripCert(0.0, c.C, np.round(c.phi * Q) / Q, np.round(c.psi * Q) / Q, c.h, None, c.product, 'rounded')
        try:
            Fm = S.lean_form(W, sk, cert, denom=Q, eta_override=0, max_sweeps=400)
        except ValueError as e:
            print(f'  denominator {Q}: {e}', flush=True)
            continue
        ok = S.check_lean_form(W, sk, Fm)
        print(f'  denominator {Q}: exact certificate with eta = 0, C = {Fraction(Fm["C"], Q)}; '
              f'Edges check {ok} ({time.time() - t0:.0f}s)', flush=True)
        np.savez_compressed(out.replace('.npz', f'_exact_Q{Q}.npz'), phi=cert.phi, psi=cert.psi, Q=Q, C=Fm['C'])
        return True
    print('no exact eta = 0 certificate on these grids; re-solving at eta = 0 by simplex (a vertex)', flush=True)
    c2 = S.solve(W, sk, eta=0.0, product=P, method='highspy-simplex')
    np.savez_compressed(out.replace('.npz', '_vertex.npz'), phi=c2.phi, psi=c2.psi, C=c2.C)
    print(f'  simplex at eta = 0: status {c2.status}, C = {c2.C} ({time.time() - t0:.0f}s)', flush=True)
    for maxden in (1, 2, 4, 6, 12, 24, 60, 120, 840, 2520, 27720):
        fr = lambda x: Fraction(float(x)).limit_denominator(maxden)          # noqa: E731
        vals = [fr(x) for x in c2.phi.ravel()] + [fr(x) for x in c2.psi]
        Q = 1
        for v in vals:
            Q = Q * v.denominator // np.gcd(Q, v.denominator)
        phi = np.array([float(fr(x)) for x in c2.phi.ravel()]).reshape(c2.phi.shape)
        psi = np.array([float(fr(x)) for x in c2.psi])
        cert = S.StripCert(0.0, c2.C, phi, psi, c2.h, None, c2.product, 'rationalized')
        try:
            Fm = S.lean_form(W, sk, cert, denom=int(Q), eta_override=0, max_sweeps=400)
        except ValueError as e:
            print(f'  max denominator {maxden} (common {Q}): {e}', flush=True)
            continue
        ok = S.check_lean_form(W, sk, Fm)
        print(f'  max denominator {maxden}: exact certificate with eta = 0, common denominator {Q}, '
              f'C = {Fraction(Fm["C"], int(Q))}; Edges check {ok} ({time.time() - t0:.0f}s)', flush=True)
        np.savez_compressed(out.replace('.npz', f'_exact_vertex_den{maxden}.npz'), phi=phi, psi=psi, Q=Q, C=Fm['C'])
        return True
    print('no exact eta = 0 certificate found', flush=True)
    return False


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), sys.argv[3])
