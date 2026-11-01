"""The pieces of the optimal 3x3 period-2 pseudo-measure (value 16/31): for every genuine mixed
pattern in its support, the smallest period-2 orbit (tori with at most 32 cells) that contains it;
the mass is aggregated by orbit, the heaviest pieces are printed (phase 0 | phase 1) and the orbits
that carry the mass are drawn.
usage: python3 p2_pieces.py      (run from search/)"""
import sys, numpy as np, highspy

from p2avg_lp import setup, solve
from p2_coboundary import orbits, unfold, life, offsets
W, cons, terms = setup(3, 3)
x, pats, offs, A, val = solve(W, cons, terms)
h = highspy.Highs(); h.setOptionValue("output_flag", False)
h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
inf = highspy.kHighsInf
lp = highspy.HighsLp(); lp.num_col_ = A.shape[1]; lp.num_row_ = A.shape[0]
cost = np.zeros(A.shape[1]); cost[0] = 1
lo = np.full(A.shape[1], -30.0); hi = np.full(A.shape[1], 30.0); lo[0] = -inf; hi[0] = inf
lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
lp.row_lower_ = np.full(A.shape[0], -inf); lp.row_upper_ = -val
lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32); lp.a_matrix_.value_ = A.data
h.passModel(lp); h.run()
mu = -np.array(h.getSolution().row_dual); mu[mu < 1e-9] = 0; mu /= mu.sum()
# map each 3x3 pair pattern code -> orbits (p = 2 only, with rotor fraction)
syms = offsets(3, 3)
pat2orb = {}
info = []
for oid, (a, b, s, xx) in enumerate(orbits(32, periods=(2,))):
    Z0 = unfold(a, b, s, xx, 48); Z1 = life(Z0)
    rot = float((Z0[8:8+b, 8:8+a] != Z1[8:8+b, 8:8+a]).mean())
    info.append((a, b, s, rot))
    vy, vx = np.mgrid[0:b, 0:a]; vy = vy.ravel() + 8; vx = vx.ravel() + 8
    for Za, Zb in ((Z0, Z1), (Z1, Z0)):
        for off in syms:
            yy = vy[:, None] + off[None, :, 1]; xx2 = vx[:, None] + off[None, :, 0]
            P = np.concatenate([Za[yy, xx2], Zb[yy, xx2]], axis=1).astype(np.int64)
            for code in set((P << np.arange(18)).sum(axis=1).tolist()):
                pat2orb.setdefault(code, set()).add(oid)
sup = np.where(mu > 0)[0]
p0 = pats & 511; p1 = (pats >> 9) & 511
mixed = (p0 != p1) & ((p0 ^ p1) != 511)
def show(code):
    rows = []
    for t in (0, 1):
        g = [[(code >> (t*9 + j*3 + i)) & 1 for i in range(3)] for j in range(3)]
        rows.append(["".join("#" if v else "." for v in r) for r in reversed(g)])
    return "\n".join(f"   {rows[0][j]}   {rows[1][j]}" for j in range(3))
order = sup[np.argsort(-mu[sup])]
tot_mixed_gen = 0
rotmass = {}
for n in order:
    code = int(pats[n]); orbs = pat2orb.get(code, set())
    if mixed[n] and orbs:
        tot_mixed_gen += mu[n]
        best = min(orbs, key=lambda o: (info[o][0]*info[o][1], o))
        r = round(info[best][3], 3); rotmass[r] = rotmass.get(r, 0) + mu[n]
print("genuine mixed mass by rotor fraction of the smallest period-2 orbit containing the piece:")
for r in sorted(rotmass): print(f"  rotor fraction {r}: mass {rotmass[r]:.4f}")
print("\nheaviest pieces (phase 0 | phase 1; centre density, mass, kind):")
for n in order[:8]:
    code = int(pats[n]); orbs = pat2orb.get(code, set())
    kind = ("genuine" if (orbs or not mixed[n]) else "glue") + (", mixed" if mixed[n] else ", static")
    if orbs:
        best = min(orbs, key=lambda o: (info[o][0]*info[o][1], o)); a,b,s,r = info[best]
        kind += f", e.g. torus <({a},0),({s},{b})>, rotor {r:.2f}"
    print(f"mass {mu[n]:.4f}, centre density {val[n]:.1f}, {kind}\n{show(code)}")
orbmass = {}
orbs_list = list(orbits(32, periods=(2,)))
for n in order:
    code = int(pats[n]); orbs = pat2orb.get(code, set())
    if mixed[n] and orbs:
        best = min(orbs, key=lambda o: (info[o][0]*info[o][1], o))
        orbmass[best] = orbmass.get(best, 0) + mu[n]
print("\norbits carrying the genuine mixed mass:")
for o, m in sorted(orbmass.items(), key=lambda t: -t[1])[:6]:
    a, b, s, xx = orbs_list[o]; r = info[o][3]
    print(f"orbit {o}: torus <({a},0),({s},{b})>, N={a*b}, rotor {r:.3f}, mass {m:.4f}")
    Z0 = unfold(a, b, s, xx, 48); Z1 = life(Z0)
    for j in reversed(range(8, 8 + 2*b)):
        print("   " + "".join("#" if Z0[j, i] else "." for i in range(8, 8 + 2*a)) + "   " +
              "".join("#" if Z1[j, i] else "." for i in range(8, 8 + 2*a)))
# data for paper/figures/make_pieces_fig.py
import json
def grid_of(code, t):
    return [[(code >> (t * 9 + j * 3 + i)) & 1 for i in range(3)] for j in range(3)]
def distinct(cands, m):
    # one representative per mass value (equal masses are symmetric images)
    out = []
    for n in cands:
        if all(abs(mu[n] - mu[q]) > 1e-7 for q in out):
            out.append(n)
        if len(out) == m:
            break
    return out
gen_top = distinct([n for n in order if mixed[n] and pat2orb.get(int(pats[n]))], 3)
glue_top = distinct([n for n in order if mixed[n] and not pat2orb.get(int(pats[n]))], 3)
def orbit_crop(oid, w, h):
    a, b, s, xx = orbs_list[oid]
    Z0 = unfold(a, b, s, xx, 48); Z1 = life(Z0)
    return [[[int(Z[8 + j, 8 + i]) for i in range(w)] for j in range(h)] for Z in (Z0, Z1)]
o212 = next(o for o, (a, b, s, r) in enumerate(info) if (a, b, s) == (5, 5, 2))
json.dump({"orbit": {"lattice": [5, 2, 5], "phases": orbit_crop(o212, 10, 10)},
           "genuine": [{"mass": float(mu[n]), "dens": float(val[n]),
                        "phases": [grid_of(int(pats[n]), 0), grid_of(int(pats[n]), 1)]} for n in gen_top],
           "glue": [{"mass": float(mu[n]), "dens": float(val[n]),
                     "phases": [grid_of(int(pats[n]), 0), grid_of(int(pats[n]), 1)]} for n in glue_top]},
          open('../paper/figures/pieces.json', 'w'), indent=1)
print("wrote ../paper/figures/pieces.json")
