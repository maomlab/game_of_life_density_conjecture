"""M.3: which edges of the tight set T lie on the product cycle of a genuine band  (2026-12-08).

[CR conj:genuine] is a statement about edges: T equals the union of the edge sets of the band cycles
of genuine (doubly periodic, density exactly 1/2) configurations.  A simple cycle of T spliced from
two genuine cycles at a shared vertex need not itself be genuine, while all its edges are.  This
traces every band reported genuine by csrc/band_genuine.c (lines "pP u v reach=... genuine ...", hex
codes) through the tight step edges from every vertex, keeps the traces that close, and reports the
covered fraction of T, and for each QUERY band (same line format, e.g. the non-genuine ones) whether
each of its tight product cycles is covered edge by edge.
usage: python3 search/m3_tight_cover.py TIGHT.npz GENUINE.txt[,GENUINE2.txt...] [QUERY.txt]"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

z = np.load(sys.argv[1])
sl, src, dst, c, kind = z['slack'], z['src'], z['dst'], z['c'], z['kind']
T = (sl < 1e-12) & (kind == 0)
te = np.flatnonzero(T)
key = src[te].astype(np.int64) * 64 + c[te]
o = np.argsort(key)
ks, es = key[o], te[o]
starts = np.unique(src[te]).astype(np.int64)
dl = {(S.top(d), S.bot(d)): d for d in range(64)}


def letters(p, u, v):
    return [dl[((u >> (4 * j)) & 15, (v >> (4 * j)) & 15)] for j in range(p)]


def cycles(L):
    """Edge arrays (len(L) x ncycles) of the closed traces of L through T."""
    cur = starts.copy()
    path = []
    for d in L:
        q = cur * 64 + d
        i = np.minimum(np.searchsorted(ks, q), len(ks) - 1)
        ok = (ks[i] == q) & (cur >= 0)
        e = np.where(ok, es[i], -1)
        path.append(e)
        cur = np.where(ok, dst[np.maximum(e, 0)], -1)
    back = np.flatnonzero((cur == starts) & (cur >= 0))
    return np.array([p[back] for p in path])


def read(fn, verdict=None):
    out = []
    for line in open(fn):
        f = line.split()
        if len(f) < 5 or not f[0].startswith('p') or (verdict and f[4] != verdict):
            continue
        p = int(f[0][1:].split('x')[0])
        if 'x' in f[0]:
            p = int(f[0].split('x')[1])
        out.append((p, int(f[1], 16), int(f[2], 16)))
    return out


cov = np.zeros(len(sl), bool)
gen = [b for fn in sys.argv[2].split(',') for b in read(fn, 'genuine')]
nocyc = 0
for p, u, v in gen:
    P = cycles(letters(p, u, v))
    if P.size == 0:
        nocyc += 1
        continue
    cov[P.ravel()] = True
print(f'{len(gen)} genuine bands ({nocyc} without a closed trace in T); T: {len(te)} step edges, '
      f'{int(cov[te].sum())} covered ({100 * cov[te].mean():.1f}%)', flush=True)
if len(sys.argv) > 3:
    for p, u, v in read(sys.argv[3]):
        P = cycles(letters(p, u, v))
        if P.size == 0:
            print(f'p{p}: no closed trace in T')
            continue
        unc = [int((~cov[P[:, j]]).sum()) for j in range(P.shape[1])]
        print(f'p{p}: {P.shape[1]} tight product cycles; uncovered edges per cycle {unc}')
