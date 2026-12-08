"""M.3: cover the tight set T edge by edge with genuine bands  (2026-12-08).

Starting from the coverage of search/m3_tight_cover.py, repeat: for every uncovered tight step edge
s -> t take the shortest cycle through it inside T (round 0: unit lengths; later rounds: random
lengths in [1, 2) so that other cycles come up), dedupe the bands up to rotation, test them with
csrc/band_genuine.c (bin/band_genuine_w2, horizontal period <= 64) at their period, and add the edges of
the genuine ones to the coverage.  Edges whose cycles keep failing are the candidates for a
counterexample to [CR conj:genuine] (an edge of T on no genuine band).
Appends band_genuine's lines to OUT.txt (format of search/logs/m3_genuine_d5_tight.txt).
usage: [ROUNDS=4 PMAX=64 LOG2HC=26] python3 search/m3_tight_target.py TIGHT.npz WL.bin GENUINE.txt[,...] OUT.txt"""
import collections
import os
import subprocess
import sys
import tempfile
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import dijkstra

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
sys.argv, args = sys.argv[:1] + sys.argv[1:2] + sys.argv[3:4], sys.argv   # m3_tight_cover's argv
import m3_tight_cover as C  # noqa: E402   (computes the initial coverage C.cov)
sys.argv = args
tight_npz, wl, out = args[1], args[2], args[4]
rounds = int(os.environ.get('ROUNDS', '4'))
pmax = int(os.environ.get('PMAX', '64'))
log2hc = os.environ.get('LOG2HC', '26')
rng = np.random.default_rng(0)
t0 = time.time()

te = C.te
n = int(C.z['nverts'])
src, dst, c = C.src, C.dst, C.c
cov = C.cov
tested = set()
vid = np.unique(np.concatenate([src[te], dst[te]]))      # vertices of T, renumbered
nv = len(vid)
ls, ld = np.searchsorted(vid, src[te]), np.searchsorted(vid, dst[te])
letter = {(int(a), int(b)): int(x) for a, b, x in zip(ls, ld, c[te])}
for rnd in range(rounds):
    unc = te[~cov[te]]
    print(f'round {rnd}: {len(unc)} uncovered tight edges ({time.time() - t0:.0f}s)', flush=True)
    if len(unc) == 0:
        break
    wts = np.ones(len(te)) if rnd == 0 else 1.0 + rng.random(len(te))
    G = sp.csr_matrix((wts, (ls, ld)), shape=(nv, nv))
    # one Dijkstra per distinct head vertex t of an uncovered edge: shortest t -> s closes s -> t
    us, ud = np.searchsorted(vid, src[unc]), np.searchsorted(vid, dst[unc])
    heads = np.unique(ud)
    bands = {}
    for i in range(0, len(heads), 256):
        hs = heads[i:i + 256]
        dist, pred = dijkstra(G, indices=hs, return_predecessors=True)
        row = {int(h): j for j, h in enumerate(hs)}
        for k in np.flatnonzero(np.isin(ud, hs)):
            e = unc[k]
            j = row[int(ud[k])]
            s = int(us[k])
            if not np.isfinite(dist[j, s]):
                continue
            path = [s]
            while path[-1] != int(ud[k]):
                path.append(int(pred[j, path[-1]]))
            vs = path[::-1]                          # t ... s
            L = [int(c[e])]
            for a, b in zip(vs[:-1], vs[1:]):        # letters along t -> ... -> s (an edge of T)
                L.append(letter[(a, b)])
            if len(L) > pmax:
                continue
            r = min(tuple(L[k:] + L[:k]) for k in range(len(L)))
            if r not in tested:
                bands[r] = e
    tested.update(bands)
    byp = collections.defaultdict(list)
    for r in bands:
        byp[len(r)].append(r)
    print(f'  {len(bands)} new bands; periods {sorted((p, len(v)) for p, v in byp.items())} ({time.time() - t0:.0f}s)', flush=True)
    res = collections.Counter()
    for p, rs in sorted(byp.items()):
        if p < 3:
            continue
        with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
            for r in rs:
                u = sum(S.top(d) << (4 * j) for j, d in enumerate(r))
                v = sum(S.bot(d) << (4 * j) for j, d in enumerate(r))
                f.write(f'{u:x} {v:x}\n')
            qf = f.name
        o = subprocess.run([os.path.join(ROOT, 'bin/band_genuine_w2'), wl, str(p), qf], capture_output=True, text=True,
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
    print(f'  verdicts {dict(res)}; covered now {int(cov[te].sum())} of {len(te)} ({time.time() - t0:.0f}s)', flush=True)
np.save(out.replace('.txt', '_uncovered.npy'), te[~cov[te]])
print(f'done: {int((~cov[te]).sum())} tight edges on no genuine band found', flush=True)
