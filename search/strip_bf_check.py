"""Independent check of an exact strip certificate (2026-12-10): integer Bellman-Ford in numpy over
every step edge of the depth-4 product of a class union (no csrc/cycle_mean.c, no SCC restriction, no
warm start).  Weight of a step edge: D chi - phi(kk, BOT c) + phi(k, TOP c) (chi = 127: no window, 0);
the certificate holds (max cycle mean <= 0, eta = 0) iff the longest-path relaxation from 0 reaches a
fixed point.

usage: [WORDS=5555,aaaa] [DEPTH=4] [BONUS_CLASSES=HEX,... BONUS_SCALE=b] python3 search/strip_bf_check.py CLASSES.json CERT_exact.npz [MAX_SWEEPS]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()
classes = [int(r) for r in json.load(open(sys.argv[1]))]
z = np.load(sys.argv[2])
phiD, D = z['phiD'].astype(np.int64), int(z['D'])
maxsw = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
DEPTH = int(os.environ.get('DEPTH', '4'))   # (2026-12-11) depth-5 certificates
sk = S.with_words_env(S.product_skeleton(S.extension_skeleton(W, DEPTH, 'up'), S.extension_skeleton(W, DEPTH, 'down')))
PA = S.build_product_arrays(W, sk)
assert PA.K == phiD.shape[0], (PA.K, phiD.shape)
TOP, BOT = S._topbot()
st = PA.kind == 0
s, t, c = PA.src[st].astype(np.int64), PA.dst[st].astype(np.int64), PA.c[st]
chi = PA.chi[st].astype(np.int64)
if os.environ.get('BONUS_CLASSES'):   # (2026-12-12, F.1) the defect-cost form b chi + 1[window in X]
    b_ = int(os.environ.get('BONUS_SCALE', '1'))
    bx_ = np.unique(pairwin.canon_table()[[int(x, 16) for x in os.environ['BONUS_CLASSES'].split(',')]])
    on_ = np.isin(S.edge_window_classes(PA, W)[st], bx_) & (chi != 127)
    chi = np.where(chi != 127, b_ * chi + on_, 127)
    print(f'BONUS: weights from {b_} chi + 1 on {int(on_.sum())} window edges (classes {",".join(hex(int(x)) for x in bx_)})', flush=True)
w = np.where(chi != 127, chi * D, 0) - phiD[PA.kk[st], BOT[c]] + phiD[PA.k[st], TOP[c]]
print(f'{len(classes)} classes, {len(W)} windows, K {PA.K}, {PA.nverts} vertices, {len(s)} step edges, D {D} '
      f'({time.time() - t0:.0f}s)', flush=True)
h = np.zeros(PA.nverts, dtype=np.int64)
for sweep in range(1, maxsw + 1):
    nh = h.copy()
    np.maximum.at(nh, t, h[s] + w)
    if np.array_equal(nh, h):
        assert (h[s] + w <= h[t]).all()
        print(f'fixed point after {sweep} sweeps: every step edge holds, max cycle mean <= 0: CERTIFIED '
              f'(max |h| {int(np.abs(h).max())}) ({time.time() - t0:.0f}s)', flush=True)
        sys.exit(0)
    h = nh
    if sweep % 100 == 0:
        print(f'  sweep {sweep}: {int((h[s] + w > h[t]).sum())} violated edges ({time.time() - t0:.0f}s)', flush=True)
print('no fixed point within the sweep limit: NOT certified', flush=True)
sys.exit(1)
