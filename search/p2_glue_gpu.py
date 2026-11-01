"""Genuine pieces and glue in the near-optimal period-2 pseudo-measures of larger thin windows.

For windows beyond the reach of interior-point solvers we take the entropy-smoothed dual of
ext/p2big.py (ext/p2avg_{k}{l}.npy) and its softmax distribution pi ~ exp(beta * v_P), which at the
final beta is an approximately optimal pseudo-measure (A^T pi is the gradient of the smoothed dual,
close to zero at the optimum).  Its mass is split, as in p2_genuine_mass.py, into patterns that
occur in a known density-1/2 orbit of period dividing 2 (tori with at most 32 cells, cylinders of
vertical period w in CYL) and glue, and by type (static, complementary, mixed).
usage: [CYL=2,3,4,5,6] [BETA=10000] python3 p2_glue_gpu.py COLS ROWS      (run from search/)"""
import os
import sys
import time
import numpy as np
sys.path.insert(0, 'ext')
from incenum import enumerate_admissible
from p2avg_lp import setup
from p2big import index_terms_W
from p2_coboundary import patterns

k, l = int(sys.argv[1]), int(sys.argv[2])
beta = float(os.environ.get('BETA', '10000'))
t0 = time.time()
W, cons, terms = setup(k, l)
pats = enumerate_admissible(W, cons)
idx = {q: i for i, q in enumerate(W)}
val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.float64)
T = index_terms_W(pats, W, terms, val)
x = np.load(f'ext/p2avg_{k}{l}.npy')
v = val.copy()
o = 0
for i0, i1, n in T:
    v += x[o:o + n][i1] - x[o:o + n][i0]
    o += n
assert o == len(x)
del T
pi = np.exp(beta * (v - v.max()))
pi /= pi.sum()
print(f"{k}x{l}: {len(pats)} patterns, max v {v.max():.6f}, E_pi density {np.dot(pi, val):.6f} "
      f"({time.time() - t0:.0f}s)", flush=True)
# genuine patterns, encoded with the bit order (layer, row, column) = W order
G, _ = patterns(k, l, 32)
if os.environ.get('CYL'):
    from p2_critical import cyl_patterns
    G = np.unique(np.concatenate([G, cyl_patterns(k, l, [int(w) for w in os.environ['CYL'].split(',')])]),
                  axis=0)
codes = (G.astype(np.int64) << np.arange(G.shape[1], dtype=np.int64)).sum(axis=1)
genuine = np.isin(pats, codes)
half = k * l
mask = (1 << half) - 1
p0, p1 = pats & mask, (pats >> half) & mask
static = p0 == p1
compl = (p0 ^ p1) == mask
print(f"  {len(G)} genuine patterns known, {genuine.sum()} admissible ({time.time() - t0:.0f}s)")
for name, part in (('genuine', genuine), ('glue', ~genuine)):
    row = []
    for tname, tm in (('static', static), ('complementary', compl), ('mixed', ~static & ~compl)):
        m = part & tm
        ms = pi[m].sum()
        row.append(f"{tname} {ms:.4f}" + (f" (density {np.dot(pi[m], val[m]) / ms:.4f})" if ms > 1e-12 else ""))
    print(f"  {name}: mass {pi[part].sum():.4f}; " + ", ".join(row), flush=True)
# the heaviest glue patterns, for p2_extend_sat.py
top = np.argsort(-np.where(genuine, 0, pi))[:int(os.environ.get('TOP', '300'))]
np.save(f'logs/p2_glue_{k}{l}_top.npy', np.stack([pats[top], (pi[top] * 1e12).astype(np.int64),
                                                  (val[top] * 2).astype(np.int64)], axis=1))
print(f"  saved the {len(top)} heaviest glue patterns (mass {pi[top].sum():.4f}) to "
      f"logs/p2_glue_{k}{l}_top.npy", flush=True)
