"""R.1' (2026-12-11): the support of a decoded fake in its skeleton.
Rebuilds the product graph of search/strip_fake_class.py (69 classes + CLASSES at DEPTH), reads the
interior dual of OUT.npz (a maximally supported optimal fake), and reports how many skeleton states and
product vertices carry dual mass, and how concentrated the mass is (states carrying 90/99/99.9 %).
A localized refinement S x_U A [structure note prop:localized] is small only if U is.
usage: DEPTH=4 python3 search/strip_fake_support.py FAKE.npz CLASS_HEX[+...]"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
z = np.load(sys.argv[1])
group = [int(x, 16) for x in sys.argv[2].split('+')]
depth = int(os.environ.get('DEPTH', '4'))
base = [int(r) for r in json.load(open(os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json')))]
adm = np.flatnonzero(pairwin.admissible_table())
W = np.intersect1d(pairwin.class_members(base + group), adm)
sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
PA = S.build_product_arrays(W, sk)
dual = np.asarray(z['dual'])[:PA.nedges]
step = (PA.kind == 0) & (PA.chi != 127)
tot = dual[step & (dual > 0)].sum()
print(f'K {sk.K}, {PA.nverts} vertices, {PA.nedges} edges; step dual mass {tot:.6g}')
for tol in (1e-12, 1e-10, 1e-8, 1e-6):
    e = step & (dual > tol * tot)
    U = np.unique(np.r_[PA.k[e], PA.kk[e]])
    V = np.unique(np.r_[PA.src[e], PA.dst[e]])
    print(f'  dual > {tol:g}: {int(e.sum())} edges, {len(V)} product vertices ({len(V) / PA.nverts:.1%}), '
          f'|U| = {len(U)} skeleton states ({len(U) / sk.K:.1%}), mass {dual[e].sum() / tot:.6f}')
# concentration: mass per skeleton state (each edge counted on both copies, half each)
ms = np.zeros(sk.K)
e = step & (dual > 0)
np.add.at(ms, PA.k[e], dual[e] / 2)
np.add.at(ms, PA.kk[e], dual[e] / 2)
cs = np.cumsum(np.sort(ms)[::-1]) / ms.sum()
for q in (0.5, 0.9, 0.99, 0.999):
    print(f'  {q:.1%} of the mass on {int(np.searchsorted(cs, q)) + 1} states')
