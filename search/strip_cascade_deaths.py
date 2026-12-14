"""Dual mass on restart edges of a cascade LP (2026-12-14): the check of the cascade's key-balance induction.

On the sector's own windows no fake of the cascade should contain a death (search/strip_cascade_skel.py):
every edge on which the top or the bottom run restarts a component should carry no optimal dual mass.
Rebuilds the product of `strip_coupled_eta.py CASCADE=1` (same order of edges) and sums the dual
(DUMP_DUAL) over the edges by the shallowest depth that dies, for the top and the bottom run.

usage: SKEL_CLASSES=..json BASE_CLASSES=..json DUMP_DUAL=dual.npz [NO_NEST=1] python3 search/strip_cascade_deaths.py DEPTH"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402
from strip_cascade_skel import cascade_skeleton  # noqa: E402

t0 = time.time()
d = int(sys.argv[1])
adm = np.flatnonzero(pairwin.admissible_table())
skc = [int(r) for r in json.load(open(os.environ['SKEL_CLASSES']))]
bc = json.load(open(os.environ['BASE_CLASSES']))
bc = bc['S'] if isinstance(bc, dict) else bc
Wsk = np.intersect1d(pairwin.class_members(skc), adm)
W = np.intersect1d(pairwin.class_members(sorted(set(int(r) for r in bc) | set(skc))), adm)
R = {}
sk = cascade_skeleton(Wsk, W, d, nested=not os.environ.get('NO_NEST'), restarts=R)
S.skeleton_table(sk)
PA = S.build_product_arrays(W, sk)
dual = np.load(os.environ['DUMP_DUAL'])['dual'].astype(float)
assert len(dual) == PA.nedges, (len(dual), PA.nedges)
ko = np.array([x if isinstance(x, (int, np.integer)) else -1 for x in sk.states], dtype=np.int64)   # DEAD -> -1
nr = max(max(r for r, _ in R) if R else 0, int(ko.max())) + 1
Rt = np.zeros((nr, 16), dtype=np.int8)
for (r, g), j in R.items():
    Rt[r, g] = j
TOP, BOT = S._topbot()
st = PA.kind == 0
rt = np.where(st & (ko[PA.k] >= 0), Rt[ko[PA.k], TOP[PA.c]], 0)
rb = np.where(st & (ko[PA.kk] >= 0), Rt[ko[PA.kk], BOT[PA.c]], 0)
tot = dual.sum()
print(f'{len(W)} windows, depth {d}: {PA.nedges} edges; dual mass {tot:.6g} on {int((dual > 1e-9 * tot).sum())} edges '
      f'({time.time() - t0:.0f}s)')
for name, r_ in (('top', rt), ('bottom', rb)):
    for j in range(1, d + 1):
        m = rt == j if name == 'top' else rb == j
        print(f'  {name} run, shallowest death at depth {j}: {int(m.sum())} edges, dual mass {dual[m].sum() / tot:.3e}')
both = (rt > 0) | (rb > 0)
print(f'dual mass on edges with any restart: {dual[both].sum() / tot:.3e} (edges {int(both.sum())})')
