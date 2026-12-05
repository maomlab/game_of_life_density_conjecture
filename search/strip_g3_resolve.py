"""G.3 data: the 69-class depth-4 LP re-solved on the C pipeline, saving everything the exact rounding
needs (compute roadmap prop:round): phi, psi, vertex potentials h, the edge duals, and the product
arrays (src, dst, k, kk, c, chi).  usage: python3 search/strip_g3_resolve.py OUT.npz [METHOD]"""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

out = sys.argv[1]
method = sys.argv[2] if len(sys.argv) > 2 else 'highspy-ipm'
t0 = time.time()
W = S.window_set('classes:' + os.path.join(os.path.dirname(__file__), '..', 'hpc/units/data/support_A2D_3x10.json'))
depth = int(os.environ.get('DEPTH', '4'))
sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
PA = S.build_product_arrays(W, sk)
print(f'product: K={sk.K} vertices={PA.nverts} edges={PA.nedges} ({time.time() - t0:.0f}s)', flush=True)
c = S.solve_arrays(PA, method=method)
print(f'LP eta {c.eta:.3e} status {c.status} ({time.time() - t0:.0f}s)', flush=True)
np.savez_compressed(out, phi=c.phi, psi=c.psi, h=c.h, dual=c.dual, eta=c.eta, C=c.C,
                    src=PA.src, dst=PA.dst, kind=PA.kind, k=PA.k, kk=PA.kk, c=PA.c, chi=PA.chi, nverts=PA.nverts)
ev, ok, _ = S.exact_slack(PA, c.phi, 1 << 30)
print(f'exact slack (2^-30 grid) {ev} = {float(ev):.3e} certified {ok} ({time.time() - t0:.0f}s)', flush=True)
