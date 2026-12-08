"""Bands of the tight set T from search/m3_tight.py  (M.3, 2026-12-07).

T = step edges with slack < 1e-12 at the interior point.  Reports (1) for each period-10 band of
search/logs/m3_genuine_p10.txt whether some product cycle of it lies in T, by genuineness; (2) the
strongly connected components of T and, for the components of at most MAXC vertices, their simple
cycles as bands (top/bottom nibble words, up to rotation), written to OUT.txt in the format of
search/logs/m3_genuine_p10.txt's first two columns, for csrc/band_genuine.c.
Larger components: MINC (skip smaller ones), LBOUND (cycle length bound) and CAP (cycles kept per
component) sample their short cycles.
usage: [MINC=61 LBOUND=40 CAP=2000] python3 search/m3_tight_bands.py TIGHT.npz OUT.txt [MAXC]"""
import itertools
import collections
import os
import sys

import networkx as nx
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
z = np.load(sys.argv[1])
maxc = int(sys.argv[3]) if len(sys.argv) > 3 else 60
minc = int(os.environ.get('MINC', '0'))
lbound = int(os.environ['LBOUND']) if 'LBOUND' in os.environ else None
cap = int(os.environ['CAP']) if 'CAP' in os.environ else None
sl, src, dst, c, kind, chi = z['slack'], z['src'], z['dst'], z['c'], z['kind'], z['chi']
T = sl < 1e-12
step = kind == 0
print('T edges (all kinds):', int(T.sum()), ' step:', int((T & step).sum()))

# (1) the period-10 bands of the depth-4 analysis
bands, gen = [], []
for line in open(os.path.join(ROOT, 'search/logs/m3_genuine_p10.txt')):
    f = line.split()
    bands.append((int(f[0]), int(f[1])))
    gen.append(f[3])
dl = {(S.top(d), S.bot(d)): d for d in range(64)}
eidx = np.flatnonzero(step)
key = src[step].astype(np.int64) * 64 + c[step]
o = np.argsort(key)
ks, es = key[o], eidx[o]
starts = np.unique(src[step])
res = collections.Counter()
for (u, v), g in zip(bands, gen):
    L = [dl[((u >> (4 * j)) & 15, (v >> (4 * j)) & 15)] for j in range(10)]
    cur = starts.astype(np.int64)
    path = []
    for d in L:
        q = cur * 64 + d
        i = np.minimum(np.searchsorted(ks, q), len(ks) - 1)
        ok = (ks[i] == q) & (cur >= 0)
        e = np.where(ok, es[i], -1)
        path.append(e)
        cur = np.where(ok, dst[np.maximum(e, 0)], -1)
    back = np.flatnonzero((cur == starts) & (cur >= 0))
    if len(back) == 0:
        res[(g, 'no cycle')] += 1
        continue
    P = np.array([p[back] for p in path])
    res[(g, 'some cycle tight' if T[P].all(axis=0).any() else 'all cycles slack')] += 1
print('period-10 bands of the depth-4 analysis:', dict(res), flush=True)

# (2) components of T and their short cycles
te = np.flatnonzero(T & step & (dst > 1))
G = nx.DiGraph()
for e in te:
    G.add_edge(int(src[e]), int(dst[e]), e=int(e))
comps = [cc for cc in nx.strongly_connected_components(G) if len(cc) > 1 or any(G.has_edge(v, v) for v in cc)]
sizes = collections.Counter(len(cc) for cc in comps)
print(f'{len(comps)} nontrivial SCCs; sizes: {sorted(sizes.items())[:40]} ... largest {max(sizes) if sizes else 0}', flush=True)
seen = set()
out = []
for cc in comps:
    if len(cc) > maxc or len(cc) < minc:
        continue
    H = G.subgraph(cc)
    for cyc in itertools.islice(nx.simple_cycles(H, length_bound=lbound), cap):
        es_ = [H.edges[cyc[i], cyc[(i + 1) % len(cyc)]]['e'] for i in range(len(cyc))]
        L = [int(c[e]) for e in es_]
        p = len(L)
        rots = [tuple(L[i:] + L[:i]) for i in range(p)]
        r = min(rots)
        if r in seen:
            continue
        seen.add(r)
        u = sum(S.top(d) << (4 * j) for j, d in enumerate(r))
        v = sum(S.bot(d) << (4 * j) for j, d in enumerate(r))
        out.append((p, u, v, int(chi[es_].astype(np.int64).sum())))
out.sort()
with open(sys.argv[2], 'w') as f:
    for p, u, v, sc in out:
        f.write(f'{u} {v} {p} {sc}\n')
print(f'{len(out)} distinct bands in components of {minc}..{maxc} vertices; by period: '
      f'{sorted(collections.Counter(p for p, *_ in out).items())}', flush=True)
