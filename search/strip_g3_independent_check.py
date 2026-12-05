"""Independent check of the exact eta = 0 certificate on the 69 classes at extension depth 4.

The certificate (integer phi over a common denominator D) was found with the C product builder and
checked with csrc/cycle_mean.c.  This check shares neither: it builds the product graph in Python
(strips.build_product, untrimmed), recomputes integer vertex potentials by Bellman-Ford at eta = 0
(strips.lean_form), and verifies the four conditions of StripRegular.Edges by direct enumeration over
the window set and the skeleton (strips.check_lean_form).
usage: python3 search/strip_g3_independent_check.py CERT.npz"""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

t0 = time.time()
z = np.load(sys.argv[1])
phiD, D = z['phiD'], int(z['D'])
W = S.window_set('classes:' + os.path.join(os.path.dirname(__file__), '..', 'hpc/units/data/support_A2D_3x10.json'))
sk = S.product_skeleton(S.extension_skeleton(W, 4, 'up'), S.extension_skeleton(W, 4, 'down'))
S.skeleton_table(sk)                      # assigns the skeleton indices in the same order as the C pipeline
assert sk.K == phiD.shape[0], (sk.K, phiD.shape)
print(f'skeleton states {sk.K}, denominator {D} ({time.time() - t0:.0f}s)', flush=True)
cert = S.StripCert(0.0, 0.0, phiD.astype(np.float64) / D, np.zeros(sk.K), None, None, None, 'exact')
F = S.lean_form(W, sk, cert, denom=D, eta_override=0, max_sweeps=100000)
print(f'Bellman-Ford at eta = 0 converged; C = {F["C"]}/{D}; |h1| = {len(F["h1"])}, |h2| = {len(F["h2"])} '
      f'({time.time() - t0:.0f}s)', flush=True)
ok = S.check_lean_form(W, sk, F)
print(f'StripRegular.Edges conditions, enumerated directly: {ok} ({time.time() - t0:.0f}s)', flush=True)
