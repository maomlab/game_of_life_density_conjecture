"""The fake of a class addition with eta > 0 at depth DEPTH  (2026-12-06).

Solves the strip LP of `strips.solve_arrays` on the 69 classes plus the given classes (product of the
up and down extension skeletons of depth DEPTH) and decomposes the dual circulation on the checked
step edges into cycles: horizontally periodic 3-row bands of density 1/2 + (mean chi)/... that the
skeleton cannot rule out.  Prints each cycle (dual weight, length, mean chi, band picture) and writes
them as JSON lines to OUT (letters as top/bottom nibbles, as in search/logs/m3_genuine_p10.txt).
usage: DEPTH=4 python3 search/strip_fake_class.py OUT.jsonl CLASS_HEX[+CLASS_HEX...]"""
import collections
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
out = sys.argv[1]
group = [int(x, 16) for x in sys.argv[2].split('+')]
depth = int(os.environ.get('DEPTH', '4'))
t0 = time.time()
base = [int(r) for r in json.load(open(os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json')))]
adm = np.flatnonzero(pairwin.admissible_table())
W = np.intersect1d(pairwin.class_members(base + group), adm)
sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
if os.environ.get('WORDS'):   # the R.2 word factor (Aho-Corasick), as in strip_group_cert.py
    sk = S.with_words_env(sk)
PA = S.build_product_arrays(W, sk)
c = S.solve_arrays(PA, method='highspy-ipm')
print(f'WORDS {os.environ.get("WORDS", "-")}: K {sk.K}, {PA.nverts} vertices, {PA.nedges} edges: eta {c.eta:.9g} ({time.time() - t0:.0f}s)', flush=True)
np.savez_compressed(out.replace('.jsonl', '.npz'), phi=c.phi, psi=c.psi, h=c.h, dual=c.dual, eta=c.eta, C=c.C)

tol = 1e-9
dual = np.asarray(c.dual)
use = (PA.kind == 0) & (PA.chi != 127) & (dual > tol) & (PA.dst > 1)
rem = {int(i): float(dual[i]) for i in np.flatnonzero(use)}
outs = collections.defaultdict(list)
for i in rem:
    outs[int(PA.src[i])].append(i)
cycles = []
while rem and len(cycles) < 200:
    i0 = max(rem, key=rem.get)
    path, seen = [i0], {int(PA.src[i0]): 0}
    cur = int(PA.dst[i0])
    ok = True
    while cur not in seen:
        seen[cur] = len(path)
        cand = [i for i in outs[cur] if rem.get(i, 0) > tol]
        if not cand:
            ok = False
            break
        j = max(cand, key=rem.get)
        path.append(j)
        cur = int(PA.dst[j])
    if not ok:
        del rem[i0]
        continue
    cyc = path[seen[cur]:]
    w = min(rem[i] for i in cyc)
    for i in cyc:
        rem[i] -= w
        if rem[i] <= tol:
            del rem[i]
    cycles.append((w, cyc))
with open(out, 'w') as f:
    for w, cyc in cycles:
        L = [int(PA.c[i]) for i in cyc]
        chi = PA.chi[cyc].astype(np.int64)
        u = sum(S.top(d) << (4 * j) for j, d in enumerate(L))
        v = sum(S.bot(d) << (4 * j) for j, d in enumerate(L))
        rec = dict(weight=w, length=len(L), sum_chi=int(chi.sum()), mean_chi=float(chi.mean()),
                   top=f'{u:x}', bot=f'{v:x}', rows=S.band_picture(L))
        f.write(json.dumps(rec) + '\n')
        print(f'w {w:.3g} len {len(L)} sum chi {int(chi.sum())}', *rec['rows'], sep='\n  ', flush=True)
print(f'{len(cycles)} cycles ({time.time() - t0:.0f}s)', flush=True)
