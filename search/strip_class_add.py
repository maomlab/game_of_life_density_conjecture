"""How far does the 69-class sector theorem extend toward A3?  (after G.3, 2026-12-05)

For each class of A3 outside the 69 classes of the 3x10 optimum, the window set is the 69 classes
plus that one class; the skeleton is the product of the up and down extension automata of depth
DEPTH (as for the exact depth-4 certificate); the uncoupled strip LP gives eta (floating) and the
exact cycle-mean check certifies an upper bound on 1/2 + eta/2.  Classes with eta ~ 0 are candidates
for an enlarged sector theorem; those with eta > 0 carry a fake at this depth.
EXACT=1 (default for DEPTH <= 2) adds the exact cycle-mean bound (Howard + Bellman-Ford on the
1/2^30 grid; ~40 min at depth 4, and it cannot certify eta = 0: that needs the tight-subspace
rounding of search/strip_g3_exact.py).  One JSON line per class to OUT (resumable: classes already in OUT are skipped).
usage: DEPTH=4 python3 search/strip_class_add.py OUT.jsonl [CLASS_HEX ...]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import allowed, pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
out = sys.argv[1]
depth = int(os.environ.get('DEPTH', '4'))
exact = os.environ.get('EXACT', '1' if depth <= 2 else '0') == '1'
base = [int(r) for r in json.load(open(os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json')))]
A3 = pairwin.classes(allowed.allowed_table('A3'))
cand = [int(x, 16) for x in sys.argv[2:]] or [int(c) for c in A3 if int(c) not in set(base)]
done = set()
if os.path.exists(out):
    for line in open(out):
        r = json.loads(line)
        if r['depth'] == depth:
            done.add(int(r['class'], 16))
adm = np.flatnonzero(pairwin.admissible_table())
print(f'{len(cand)} candidate classes, {len(done)} done, depth {depth}', flush=True)
for cl in cand:
    if cl in done:
        continue
    t0 = time.time()
    W = np.intersect1d(pairwin.class_members(base + [cl]), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, depth, 'up'), S.extension_skeleton(W, depth, 'down'))
    PA = S.build_product_arrays(W, sk)
    c = S.solve_arrays(PA, method='highspy-ipm')
    rec = dict(depth=depth, **{'class': f'0x{cl:05x}'}, K=int(sk.K), verts=int(PA.nverts), edges=int(PA.nedges),
               eta=float(c.eta), status=str(c.status))
    if exact:
        try:
            ev, ok, _ = S.exact_slack(PA, c.phi, 1 << 30)
            rec.update(exact_slack=str(ev), certified=bool(ok))
        except Exception as e:  # the exact check is a bonus; keep the LP value
            rec.update(exact_error=repr(e))
    rec['seconds'] = round(time.time() - t0, 1)
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps(rec), flush=True)
