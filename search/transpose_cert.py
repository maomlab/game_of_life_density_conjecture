"""The cylinder certificate for the period vector (0, A) from the one for (A, 0), by the symmetry
(i, j) <-> (j, i) of Life: the transposition maps the window of gcert_export.py `cyl A h` onto the
window of `cyl A v`, the transfer e1 onto e2, and the tables are relabelled accordingly.  The
result is checked exactly on every admissible pattern of the new window before it is written.
usage: python3 transpose_cert.py A ../GolDensity/Certs [R FILES]   (needs logs/certCylH{A}.pkl)"""
import math
import os
import pickle
import sys
from fractions import Fraction as F
import numpy as np
from certlib import keys, build_tree, factor_table
from gcert_export import window, admissible, emit, write_modules

A, outdir = int(sys.argv[1]), sys.argv[2]
RARG = int(sys.argv[3]) if len(sys.argv) > 3 else None
FARG = int(sys.argv[4]) if len(sys.argv) > 4 else None
tr = lambda q: (q[1], q[0], q[2])
Wh, consh, termsh = window("cyl", A, "h")
Wv, consv, termsv = window("cyl", A, "v")
assert sorted(map(tr, Wh)) == sorted(Wv)
d = pickle.load(open(f"logs/certCylH{A}.pkl", "rb"))
hx, L, offs = d["h"], d["L"], d["offs"]
D = L * 2 // math.gcd(L, 2)
C = D // 2
H = {dd: (pts, o) for (dd, pts), o in zip(termsh, offs)}
pats = admissible(Wv, consv)
idx = {q: n for n, q in enumerate(Wv)}
live = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
trees = []
tot = D * live.astype(object)
for dv, ptsv in termsv:
    ptsh, o = H[tr(dv)]
    assert sorted(map(tr, ptsv)) == sorted(ptsh)
    pos = [ptsh.index(tr(q)) for q in ptsv]
    used = set(keys(pats, Wv, ptsv, dv).tolist()) | set(keys(pats, Wv, ptsv, (0, 0, 0)).tolist())
    full = [None] * (1 << len(ptsv))
    for kk in used:
        kh = sum(((kk >> m) & 1) << pos[m] for m in range(len(ptsv)))
        v = hx[o + kh - 1] * D
        assert v.denominator == 1
        full[kk] = int(v)
    t = build_tree(full)
    trees.append(t)
    dense = factor_table(ptsv, t)
    k1, k0 = keys(pats, Wv, ptsv, dv), keys(pats, Wv, ptsv, (0, 0, 0))
    tot = tot + np.array([dense[a] - dense[b] for a, b in zip(k1, k0)], dtype=object)
print(f"certCylV{A}: |W|={len(Wv)} patterns={len(pats)}; exact check: max {max(tot)} <= C {C}:",
      max(tot) <= C, flush=True)
assert max(tot) <= C
name, mod = f"certCylV{A}", f"CertCylV{A}"
doc = f"Cylinder certificate: period vector (0, {A}), value {F(C, D)} (transpose of certCylH{A})."
src = emit(name, Wv, consv, termsv, trees, C, D, (0, A), "", doc)
n = len(Wv)
R = RARG if RARG else min(6, n - 4)
FILES = FARG if FARG else (4 if n >= 18 else 1)
comb = write_modules(outdir, name, mod, n, src, R, FILES)
open(os.path.join(outdir, f"{mod}Combine.txt"), "w").write(comb)
print(f"wrote {mod}: {len(src)} bytes, R={R}, files={FILES}, c/den={F(C, D)}")
