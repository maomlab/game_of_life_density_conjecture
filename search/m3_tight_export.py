"""T.2/T.4: the tight set T^ of a centre (or eps-interior) point, in the input format of csrc/band_tight_all.c
and csrc/band_genuine_T.c  (2026-12-12).

Reads the OUT.npz of search/strip_group_cert.py (phi, h, product arrays; eta = 0), recomputes the slack of
every window edge on a cycle of the product,
    slack = -chi - (h(dst) - h(src) + phi(k, TOP c) - phi(kk, BOT c)),
and writes T^ = {slack < THRESH} as int32 m, int32 src[m], uint8 letter[m], int32 dst[m] with compacted
vertex ids (the format of results/local/S69_d5_That.bin, which came from search/logs/m3_tight_d5.npz).
Prints the slack histogram (the split should be clean: T^ ~ 0, the rest clearly positive) and checks that
T^ is deterministic per (vertex, letter), which the band enumeration assumes.
usage: python3 search/m3_tight_export.py CERT.npz THAT.bin [THRESH (default 1e-7)] [SLACK_OUT.npz]"""
import os
import sys

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

z = np.load(sys.argv[1])
out = sys.argv[2]
thr = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-7
TOP, BOT = S._topbot()
src, dst, kind, k, kk, c, chi = (z[a] for a in ('src', 'dst', 'kind', 'k', 'kk', 'c', 'chi'))
n = int(z['nverts'])
phi, h = z['phi'], z['h']
st = (kind == 0) & (chi != 127)
G = sp.csr_matrix((np.ones(int((kind == 0).sum())), (src[kind == 0], dst[kind == 0])), shape=(n, n))
_, lab = connected_components(G, directed=True, connection='strong')
sz = np.bincount(lab)
onc = st & (lab[src] == lab[dst]) & ((sz[lab[src]] > 1) | (src == dst))
sl = np.full(len(src), np.inf)
e = np.flatnonzero(onc)
sl[e] = -chi[e].astype(float) - (h[dst[e]] - h[src[e]] + phi[k[e], TOP[c[e]]] - phi[kk[e], BOT[c[e]]])
print(f'{len(src)} edges, {int(st.sum())} window edges, {int(onc.sum())} on cycles; min slack {sl[e].min():.3e}')
for t in (1e-13, 1e-11, 1e-9, 1e-7, 1e-5, 1e-4, 1e-3):
    print(f'  slack < {t:g}: {int((sl[e] < t).sum())}')
T = onc & (sl < thr)
ti = np.flatnonzero(T)
ts, tl, td = src[ti], c[ti].astype(np.int64), dst[ti]
key = ts.astype(np.int64) * 64 + tl
u, inv = np.unique(key, return_inverse=True)
bad = 0
if len(u) < len(key):
    first = np.full(len(u), -1, dtype=np.int64)
    for i in range(len(key)):
        j = inv[i]
        if first[j] < 0:
            first[j] = td[i]
        elif first[j] != td[i]:
            bad += 1
print(f'|T^| = {len(ti)} (slack < {thr:g}); nondeterministic (vertex, letter) pairs: {bad}')
verts, cid = np.unique(np.concatenate([ts, td]), return_inverse=True)
with open(out, 'wb') as fh:
    np.array([len(ti)], dtype=np.int32).tofile(fh)
    cid[:len(ti)].astype(np.int32).tofile(fh)
    tl.astype(np.uint8).tofile(fh)
    cid[len(ti):].astype(np.int32).tofile(fh)
print(f'wrote {out}: {len(ti)} edges on {len(verts)} vertices')
if len(sys.argv) > 4:
    np.savez_compressed(sys.argv[4], slack=sl, src=src, dst=dst, kind=kind, c=c, chi=chi, k=k, kk=kk, nverts=n)
