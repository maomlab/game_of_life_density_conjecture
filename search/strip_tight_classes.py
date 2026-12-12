"""F.1 (2026-12-12): the classes of the tight set T of a large strip certificate, i.e. the zero set of
the defect spectrum.  kappa(c) = 0 exactly when class c has an edge in T (an implicit equality admits no
bonus), and every genuine density-1/2 configuration lives on T [SR lemma onT].

Reads the OUT.npz of search/strip_group_cert.py (product arrays; vertex descriptors are not stored) and
OUT_exact.npz (T: edge indices).  The window of a step edge e is (a, b, c_e), where b is the letter read
into its source vertex and a the letter read into that vertex's predecessor (csrc/product_build.c: a
'2u'/'2c' vertex holds the last two letters read).
With THAT.bin: also writes T in the input format of csrc/band_tight_all.c (int32 m, int32 src[m], uint8
letter[m], int32 dst[m], compacted vertex ids; T in index order) and THAT.classes.npy (the class of each).
usage: python3 search/strip_tight_classes.py CLASSES.json OUT.npz OUT_exact.npz [THAT.bin]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

t0 = time.time()
reps = sorted(set(int(pairwin.canon_table()[int(r)]) for r in json.load(open(sys.argv[1]))))
z = np.load(sys.argv[2])
T = np.load(sys.argv[3])['T']
n = int(z['nverts'])
kind = z['kind']
step = kind == 0
del kind
dst = z['dst']
c = z['c']
last = np.zeros(n, dtype=np.uint8)
last[dst[step]] = c[step]                       # the letter read into each vertex
cT = c[T].copy()
del c
src = z['src']
prev = np.zeros(n, dtype=np.uint8)
prev[dst[step]] = last[src[step]]                # the letter read into its predecessor
sT = src[T].copy()
dT = dst[T].copy()
del src, dst, step
print(f'{n} vertices; vertex letters done ({time.time() - t0:.0f}s)', flush=True)
W = np.intersect1d(pairwin.class_members(reps), np.flatnonzero(pairwin.admissible_table()))
lut = np.full(1 << 18, -1, dtype=np.int64)
for code in map(int, W):
    l, m_, r = S.window_letters(code)
    lut[(l << 12) | (m_ << 6) | r] = code
code = lut[(prev[sT].astype(np.int64) << 12) | (last[sT].astype(np.int64) << 6) | cT.astype(np.int64)]
chiT = z['chi'][T]
win = chiT != 127
assert (code[win] >= 0).all(), 'a tight window edge reads a window outside W'
cls = pairwin.canon_table()[code[win]]
if len(sys.argv) > 4:
    assert win.all()
    verts, cid = np.unique(np.concatenate([sT, dT]), return_inverse=True)
    with open(sys.argv[4], 'wb') as fh:
        np.array([len(T)], dtype=np.int32).tofile(fh)
        cid[:len(T)].astype(np.int32).tofile(fh)
        cT.astype(np.uint8).tofile(fh)
        cid[len(T):].astype(np.int32).tofile(fh)
    np.save(sys.argv[4].replace('.bin', '.classes.npy'), cls)
    print(f'wrote {sys.argv[4]}: {len(T)} edges on {len(verts)} vertices', flush=True)
inT = set(int(x) for x in np.unique(cls))
print(f'|T| = {len(T)} ({int(win.sum())} window edges): {len(inT)} of {len(reps)} classes have T edges (kappa = 0)')
print('classes without T edges (kappa > 0):', [hex(r) for r in reps if r not in inT])
cnt = {int(k): int(v) for k, v in zip(*np.unique(cls, return_counts=True))}
print('fewest T edges:', sorted(((v, hex(k)) for k, v in cnt.items()))[:12], f'({time.time() - t0:.0f}s)')
