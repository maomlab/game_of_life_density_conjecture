"""M.3: cover the remaining tight edges with bands through two uncovered pieces  (2026-12-08).

After search/m3_tight_target.py the uncovered tight edges form small pieces (weak components of the
uncovered subgraph), in groups of four of equal size (symmetric images).  A single shortest cycle
through a piece is typically not genuine (unreachable at its period), but a band through a piece and
one of its images can be: the four uncovered period-72 cycles are genuine, each the splice of a
36-column pattern and its mirror image.  For each piece X (an edge e_X) and each other piece Y of the
same size (an edge e_Y), the closed walk e_X, shortest path to e_Y, e_Y, shortest path back to e_X is
tested at its length (<= PMAX, csrc/band_genuine.c with BG_WORDS=3); genuine ones add their edges to the
coverage.  Appends band_genuine's lines to OUT.txt.
usage: [PMAX=96 LOG2HC=26] python3 search/m3_tight_pairs.py TIGHT.npz WL.bin GENUINE.txt[,...] OUT.txt"""
import collections
import os
import subprocess
import sys
import tempfile
import time

import networkx as nx
import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import dijkstra

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
sys.argv, args = sys.argv[:1] + sys.argv[1:2] + sys.argv[3:4], sys.argv
import m3_tight_cover as C  # noqa: E402
sys.argv = args
wl, out = args[2], args[4]
pmax = int(os.environ.get('PMAX', '96'))
log2hc = os.environ.get('LOG2HC', '26')
t0 = time.time()
te, cov, src, dst, c = C.te, C.cov, C.src, C.dst, C.c
vid = np.unique(np.concatenate([src[te], dst[te]]))
nv = len(vid)
ls, ld = np.searchsorted(vid, src[te]), np.searchsorted(vid, dst[te])
letter = {}
for a, b, x in zip(ls, ld, c[te]):
    letter.setdefault((int(a), int(b)), int(x))
G = sp.csr_matrix((np.ones(len(te)), (ls, ld)), shape=(nv, nv))
G.data[:] = 1.0                                          # (parallel edges were summed)
unc = np.flatnonzero(~cov[te])                            # indices into te
U = nx.DiGraph()
for i in unc:
    U.add_edge(int(ls[i]), int(ld[i]), i=int(i))
pieces = [U.subgraph(cc) for cc in nx.weakly_connected_components(U)]
rep = [next(iter(H.edges(data='i')))[2] for H in pieces]   # one uncovered edge per piece
size = [H.number_of_nodes() for H in pieces]
print(f'{len(unc)} uncovered edges in {len(pieces)} pieces ({time.time() - t0:.0f}s)', flush=True)
heads = np.unique([ld[i] for i in rep])
dist, pred = dijkstra(G, indices=heads, return_predecessors=True)
hrow = {int(h): j for j, h in enumerate(heads)}


def path(a, b):
    """Vertices of a shortest path a -> b (a must be a head)."""
    j = hrow[a]
    if not np.isfinite(dist[j, b]):
        return None
    p = [b]
    while p[-1] != a:
        p.append(int(pred[j, p[-1]]))
    return p[::-1]


bands = {}
for x in range(len(pieces)):
    for y in range(len(pieces)):
        if y == x or size[y] != size[x]:
            continue
        ex, ey = rep[x], rep[y]
        p1 = path(int(ld[ex]), int(ls[ey]))
        p2 = path(int(ld[ey]), int(ls[ex]))
        if p1 is None or p2 is None:
            continue
        L = [int(c[te[ex]])] + [letter[(a, b)] for a, b in zip(p1[:-1], p1[1:])] + [int(c[te[ey]])] + \
            [letter[(a, b)] for a, b in zip(p2[:-1], p2[1:])]
        if len(L) > pmax:
            continue
        r = min(tuple(L[k:] + L[:k]) for k in range(len(L)))
        bands.setdefault(r, (x, y))
byp = collections.defaultdict(list)
for r in bands:
    byp[len(r)].append(r)
print(f'{len(bands)} pair bands; periods {sorted((p, len(v)) for p, v in byp.items())} ({time.time() - t0:.0f}s)', flush=True)
res = collections.Counter()
before = int(cov[te].sum())
for p, rs in sorted(byp.items()):
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
        for r in rs:
            u = sum(S.top(d) << (4 * j) for j, d in enumerate(r))
            v = sum(S.bot(d) << (4 * j) for j, d in enumerate(r))
            f.write(f'{u:x} {v:x}\n')
        qf = f.name
    o = subprocess.run([os.path.join(ROOT, 'bin/band_genuine_w3'), wl, str(p), qf], capture_output=True, text=True,
                       env=dict(os.environ, BG_LOG2HC=log2hc)).stdout
    os.unlink(qf)
    with open(out, 'a') as f:
        for line in o.splitlines():
            f.write(f'p{p} {line}\n')
            fs = line.split()
            verdict = 'overflow' if fs[-1] == 'overflow' else fs[3]
            res[verdict] += 1
            if verdict == 'genuine':
                P = C.cycles(C.letters(p, int(fs[0], 16), int(fs[1], 16)))
                cov[P.ravel()] = True
    print(f'  p{p}: {len(rs)} bands; verdicts so far {dict(res)}; covered {int(cov[te].sum())} of {len(te)} '
          f'({time.time() - t0:.0f}s)', flush=True)
print(f'done: covered {before} -> {int(cov[te].sum())} of {len(te)}; {int((~cov[te]).sum())} tight edges on no genuine band found',
      flush=True)
np.save(out.replace('.txt', '_uncovered.npy'), te[~cov[te]])
