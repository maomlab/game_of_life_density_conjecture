"""Exact screen for class additions at depth 4: does the exact 69-class certificate survive?  (2026-12-06)

For a class outside the 69, the window set W' = 69 classes + that class gives a new depth-4 extension
skeleton (up x down).  The exact letter potentials phiD of
results/local/S69_depth4_exact_certificate.npz are carried over to it along the joint run of the new
and the old skeleton (breadth-first search over pairs (new state, old state or dead) from the starts):
a new state paired with a live old state takes that state's phi (the smallest index if there are
several), a new state paired only with the dead state gets phi = 0.  When the two tables are equal
this is the identity.  Then `strips.lean_form` with eta = 0 (Bellman-Ford on the integer weights over
D) and `strips.check_lean_form` either certify eta = 0 exactly for W' with the carried-over phi, or
fail (no convergence: a positive cycle for this phi; the LP of search/strip_class_add.py may still
find another phi).  ~6 min per class (the skeleton build) instead of the 2.7 h floating LP.
With SAVE_PHI=PATH.npz the certified phi (with the class list) is saved.
One JSON line per class to OUT (resumable; lines without 'mapped' are from the first version, which
only handled equal tables, and are redone).
usage: python3 search/strip_class_screen.py OUT.jsonl [CLASS_HEX[+CLASS_HEX...] ...]  (a group: all its classes added at once)"""
import collections
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import allowed, pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
DEPTH = 4
out = sys.argv[1]
base = [int(r) for r in json.load(open(os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json')))]
A3 = pairwin.classes(allowed.allowed_table('A3'))
cand = [tuple(int(y, 16) for y in x.split('+')) for x in sys.argv[2:]] or [(int(c),) for c in A3 if int(c) not in set(base)]
done = set()
if os.path.exists(out):
    done = {tuple(int(y, 16) for y in r['class'].split('+')) for r in map(json.loads, open(out))
            if r['same_skeleton'] or 'mapped' in r}
adm = np.flatnonzero(pairwin.admissible_table())
z = np.load(os.path.join(ROOT, 'results/local/S69_depth4_exact_certificate.npz'))
phiD, D = z['phiD'], int(z['D'])


def skel(classes):
    W = np.intersect1d(pairwin.class_members(classes), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, DEPTH, 'up'), S.extension_skeleton(W, DEPTH, 'down'))
    return W, sk, S.skeleton_table(sk)


t0 = time.time()
_, _, T0 = skel(base)
print(f'{len(cand)} candidates, {len(done)} done; base table {T0.shape} ({time.time() - t0:.0f}s)', flush=True)
for cl in cand:
    if cl in done:
        continue
    t0 = time.time()
    W, sk, T = skel(base + list(cl))
    rec = {'class': '+'.join(f'0x{c:05x}' for c in cl), 'K': int(sk.K), 'nwin': int(len(W))}
    same = T.shape == T0.shape and bool((T == T0).all())
    rec['same_skeleton'] = same
    rel = collections.defaultdict(set)
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        a, b = stack.pop()
        rel[a].add(b)
        for g in range(16):
            na = int(T[a, g])
            if na < 0:
                continue
            nb = int(T0[b, g]) if b >= 0 else -1
            if (na, nb) not in seen:
                seen.add((na, nb))
                stack.append((na, nb))
    phi1 = np.zeros((sk.K, 16), dtype=np.int64)
    for a, bs in rel.items():
        live = sorted(b for b in bs if b >= 0)
        if live:
            phi1[a] = phiD[live[0]]
    rec['mapped'] = sum(1 for bs in rel.values() if any(b >= 0 for b in bs))
    rec['free'] = sum(1 for bs in rel.values() if not any(b >= 0 for b in bs))
    rec['ambiguous'] = sum(1 for bs in rel.values() if sum(b >= 0 for b in bs) > 1)
    cert = S.StripCert(0.0, 0.0, phi1.astype(np.float64) / D, np.zeros(sk.K), None, None, None, 'exact')
    try:
        F = S.lean_form(W, sk, cert, denom=D, eta_override=0, max_sweeps=50000)
        rec['exact_eta0'] = bool(S.check_lean_form(W, sk, F))
        rec['h2'] = len(F['h2'])
        if rec['exact_eta0'] and os.environ.get('SAVE_PHI'):   # SAVE_PHI=PATH.npz: keep the certificate
            np.savez_compressed(os.environ['SAVE_PHI'], phiD=phi1, D=D, T=np.zeros(0, dtype=np.int64),
                                classes=np.array(base + list(cl), dtype=np.int64))
    except Exception as e:  # no convergence: a positive cycle for the carried-over phi
        rec['exact_eta0'] = False
        rec['error'] = repr(e)[:200]
    rec['seconds'] = round(time.time() - t0, 1)
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps(rec), flush=True)
