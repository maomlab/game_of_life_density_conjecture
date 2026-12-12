"""T.2 (2026-12-12): union of the per-period coverage files of csrc/band_tight_all.c (one byte per T-hat
edge, T-hat = step edges of the depth-5 tight set in the order of the mask slack < 1e-9) and comparison
with the earlier sampled coverage (search/logs/m3_genuine_d5_pairs_uncovered.npy: product edge ids).
usage: python3 search/m3_band_tight_union.py TIGHT.npz COVDIR [UNCOVERED_OLD.npy] [OUT_UNCOVERED.npy]"""
import glob
import os
import re
import sys

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

z = np.load(sys.argv[1])
te = np.flatnonzero((z['slack'] < 1e-9) & (z['kind'] == 0))
src, dst = z['src'][te], z['dst'][te]
n = int(z['nverts'])
_, lab = connected_components(sp.csr_matrix((np.ones(len(te)), (src, dst)), shape=(n, n)), directed=True, connection='strong')
sz = np.bincount(lab)
oncyc = (lab[src] == lab[dst]) & ((sz[lab[src]] > 1) | (src == dst))
files = sorted(glob.glob(os.path.join(sys.argv[2], 'p*.bin')), key=lambda f: int(re.findall(r'p(\d+)', f)[-1]))
cov = np.zeros(len(te), bool)
for f in files:
    cov |= np.fromfile(f, dtype=np.uint8).astype(bool)
ps = [int(re.findall(r'p(\d+)', f)[-1]) for f in files]
print(f'periods {min(ps)}..{max(ps)} ({len(ps)} files); T-hat edges {len(te)}, on cycles of T {int(oncyc.sum())}, '
      f'covered {int(cov.sum())} ({cov.sum() / oncyc.sum():.4%} of those on cycles); covered off cycles {int((cov & ~oncyc).sum())}')
if len(sys.argv) > 3:
    old = np.load(sys.argv[3])
    oldm = np.isin(te, old)
    print(f'earlier uncovered {int(oldm.sum())}: now covered {int((oldm & cov).sum())}, on cycles {int((oldm & oncyc).sum())}; '
          f'earlier covered but not here {int((~oldm & ~cov & oncyc).sum())}')
if len(sys.argv) > 4:
    np.save(sys.argv[4], te[oncyc & ~cov])
    print(f'uncovered on cycles: {int((oncyc & ~cov).sum())} -> {sys.argv[4]}')
