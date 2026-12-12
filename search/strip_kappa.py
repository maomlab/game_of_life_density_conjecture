"""F.1, [SR def:kappa]: the floating defect cost kappa_A(X) of a set X of window classes (2026-12-12).

kappa = the largest t in [0, 1] such that the window set A u X has an eta = 0 strip certificate for the
modified excess chi + t * 1[window in X], on the depth-DEPTH extension skeleton (up x down, times the
word automaton when WORDS is set).  kappa > 0: every configuration with windows in A u X has average
excess <= -kappa * (frequency of X windows).  The LP is `strips.solve_arrays(..., eta=0, bonus=mask)`.
An exact lower bound kappa >= 1/b comes from search/strip_group_cert.py with BONUS_CLASSES and
BONUS_SCALE=b.  X may overlap A (the cost of a class inside a certified set).
usage: [DEPTH=4] [WORDS=5555,aaaa] [SKEL_TABLE=product_table.npy] [BISECT=12 TMAX=0.25] python3 search/strip_kappa.py BASE.json X_HEX[,X_HEX...] [METHOD]
SKEL_TABLE: a saved product-skeleton table (int32 K x 16, -1 = reject) for exactly the classes of
BASE u X, e.g. results/local/S69_ext5_product_table.npy for the 69 classes at depth 5."""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()
base = [int(r) for r in json.load(open(sys.argv[1]))]
X = [int(x, 16) for x in sys.argv[2].split(',')]
method = sys.argv[3] if len(sys.argv) > 3 else 'highspy-ipm'
depth = int(os.environ.get('DEPTH', '4'))
canon = pairwin.canon_table()
classes = sorted(set(int(canon[c]) for c in base) | set(int(canon[x]) for x in X))
W = np.intersect1d(pairwin.class_members(classes), np.flatnonzero(pairwin.admissible_table()))
if os.environ.get('SKEL_TABLE'):
    T = np.load(os.environ['SKEL_TABLE'])

    def fn(s, g):
        if s == S.DEAD:
            return S.DEAD
        t = int(T[s, g])
        return S.DEAD if t < 0 else t
    sk = S.Skeleton(fn, 0, 'table')
else:
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
if os.environ.get('WORDS'):
    sk = S.with_words_env(sk)
PA = S.build_product_arrays(W, sk)
cl = S.edge_window_classes(PA, W)
mask = np.isin(cl, [int(canon[x]) for x in X])
print(f'{len(classes)} classes, {len(W)} windows, depth {depth}{" + words" if os.environ.get("WORDS") else ""}: '
      f'K {sk.K}, {PA.nverts} vertices, {PA.nedges} edges, {int(mask.sum())} edges read X ({time.time() - t0:.0f}s)',
      flush=True)
name = ",".join(hex(x) for x in X)
if os.environ.get('BISECT'):
    # (default) feasibility LPs at fixed t: kappa in [lo, hi] after BISECT steps from [0, TMAX]
    lo, hi = 0.0, float(os.environ.get('TMAX', '0.25'))
    for it in range(int(os.environ['BISECT'])):
        t = hi if it == 0 else 0.5 * (lo + hi)
        cert = S.solve_arrays(PA, eta=0.0, bonus=mask, bonus_t=t, method=method)
        ok = cert.status == 'optimal'
        print(f'  t = {t:.6g}: eta = 0 {"feasible" if ok else "infeasible"} ({cert.status}) ({time.time() - t0:.0f}s)', flush=True)
        if ok:
            lo = t
            if it == 0:
                break
        else:
            hi = t
    print(f'kappa({name}) in [{lo:.6g}, {hi:.6g}] ({time.time() - t0:.0f}s)', flush=True)
else:
    cert = S.solve_arrays(PA, eta=0.0, bonus=mask, method=method)
    print(f'kappa({name}) = {getattr(cert, "t", None)} (status {cert.status}) ({time.time() - t0:.0f}s)', flush=True)
