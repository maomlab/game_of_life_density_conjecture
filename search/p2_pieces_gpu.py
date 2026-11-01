"""Which period-2 oscillators supply the genuine mixed pieces of the near-optimal pseudo-measure of a
pair window?  As p2_pieces.py, but for the softmax distribution of the smoothed dual
(ext/p2avg_{k}{l}.npy, see p2_glue_gpu.py): every genuine mixed pattern is attributed to the
smallest period-2 orbit (tori with at most 32 cells) that contains it, and the mass is aggregated
by orbit.
usage: [BETA=10000] python3 p2_pieces_gpu.py COLS ROWS      (run from search/)"""
import os
import sys
import numpy as np
sys.path.insert(0, 'ext')
from incenum import enumerate_admissible
from p2avg_lp import setup
from p2big import index_terms_W
from p2_coboundary import orbits, unfold, life, offsets

k, l = int(sys.argv[1]), int(sys.argv[2])
beta = float(os.environ.get('BETA', '10000'))
W, cons, terms = setup(k, l)
pats = enumerate_admissible(W, cons)
idx = {q: i for i, q in enumerate(W)}
val = 0.5 * (((pats >> idx[(0, 0, 0)]) & 1) + ((pats >> idx[(0, 0, 1)]) & 1)).astype(np.float64)
T = index_terms_W(pats, W, terms, val)
x = np.load(f'ext/p2avg_{k}{l}.npy')
v = val.copy()
o = 0
for i0, i1, n in T:
    v += x[o:o + n][i1] - x[o:o + n][i0]
    o += n
del T
pi = np.exp(beta * (v - v.max()))
pi /= pi.sum()
half = k * l
mask = (1 << half) - 1
p0, p1 = pats & mask, (pats >> half) & mask
mixed = (p0 != p1) & ((p0 ^ p1) != mask)
# code -> smallest period-2 orbit containing the pattern
syms = offsets(k, l)
best, info = {}, []
for oid, (a, b, s, xx) in enumerate(orbits(32, periods=(2,))):
    Z0 = unfold(a, b, s, xx, 48)
    Z1 = life(Z0)
    rot = float((Z0[8:8 + b, 8:8 + a] != Z1[8:8 + b, 8:8 + a]).mean())
    info.append((a, b, s, rot))
    vy, vx = np.mgrid[0:b, 0:a]
    vy = vy.ravel() + 8; vx = vx.ravel() + 8
    for Za, Zb in ((Z0, Z1), (Z1, Z0)):
        for off in syms:
            yy = vy[:, None] + off[None, :, 1]; xs = vx[:, None] + off[None, :, 0]
            P = np.concatenate([Za[yy, xs], Zb[yy, xs]], axis=1).astype(np.int64)
            for code in set((P << np.arange(2 * half, dtype=np.int64)).sum(axis=1).tolist()):
                if code not in best or a * b < info[best[code]][0] * info[best[code]][1]:
                    best[code] = oid
codes = np.array(list(best.keys()), dtype=np.int64)
owner = np.array(list(best.values()), dtype=np.int64)
order = np.argsort(codes)
codes, owner = codes[order], owner[order]
pos = np.searchsorted(codes, pats)
pos[pos >= len(codes)] = 0
hit = (codes[pos] == pats) & mixed
mass = np.bincount(owner[pos[hit]], weights=pi[hit], minlength=len(info))
print(f"{k}x{l}: E_pi density {np.dot(pi, val):.6f}; genuine mixed mass {pi[hit].sum():.4f}")
for oid in np.argsort(-mass)[:6]:
    if mass[oid] < 1e-4:
        break
    a, b, s, r = info[oid]
    print(f"  orbit {oid}: torus <({a},0),({s},{b})>, N={a * b}, rotor {r:.3f}: mass {mass[oid]:.4f}")
