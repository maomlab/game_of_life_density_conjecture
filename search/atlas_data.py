"""Data of the Glue Atlas page (https://claude.ai/artifact/QP987f1TUtacDKH4g4EA3e): the allowed sets (1191 list,
A1 and A2 additions), class counts, and 19 patterns (5x5 orbit, 8x14 witness as a (7,4) word, the period-176
(7,4) oscillator, the 41-cell orbit, the 15 family minimizers).  usage (from search/): python3 atlas_data.py OUT.json"""
import json, numpy as np, networkx as nx, sys
from p2_glue_vocab import canon_table
from p2_family_core import PAIR
F = '../paper/dangerous/figures/'
canon = canon_table()
adm = np.fromfile('logs/fam_tight_tables_A1.bin', dtype=np.uint8) & 1
old = np.load('logs/p2_glue_allowed_33.npy').astype(np.int64)
a1x = np.load('logs/p2_allowed_A1_extra.npy').astype(np.int64)
a2all = np.load('logs/p2_allowed_A2_extra.npy').astype(np.int64)
a2x = np.setdiff1d(a2all, a1x)
assert len(old) == 1191 and len(a1x) == 410 and len(a2x) == 80
ncl = lambda c: len(np.unique(canon[c]))
counts = {"admissible": int(adm.sum()), "admissible_classes": int(len(np.unique(canon[adm.astype(bool)]))),
          "old": len(old), "old_classes": ncl(old), "A1": len(old) + len(a1x), "A1_classes": ncl(np.r_[old, a1x]),
          "A2": len(old) + len(a1x) + len(a2x), "A2_classes": ncl(np.r_[old, a1x, a2x]),
          "A1_new_classes": sorted(int(c) for c in np.unique(canon[a1x])),
          "A2_new_classes": sorted(int(c) for c in np.unique(canon[a2x]))}
print(counts["old_classes"], counts["A1_classes"], counts["A2_classes"], counts["admissible_classes"], len(counts["A1_new_classes"]), len(counts["A2_new_classes"]))
# the (7,4) oscillator: the cyclic component with glue
pr = np.fromfile('logs/famtight/cyc_A1_74.bin', dtype=np.uint64).reshape(-1, 2)
G = nx.DiGraph(); G.add_edges_from((int(u), int(v)) for u, v in pr)
NB = 22
best = None
for comp in nx.strongly_connected_components(G):
    if len(comp) < 100: continue
    cyc = next(nx.simple_cycles(G.subgraph(comp)))
    if len(cyc) == 176: best = cyc
x = ''.join(str(s & 1) for s in best); y = ''.join(str((s >> NB) & 1) for s in best)
# rotate so the word starts at its lexicographically least rotation (cosmetic)
k = min(range(176), key=lambda k: x[k:] + x[:k]); x, y = x[k:] + x[:k], y[k:] + y[:k]
print("P176 live", x.count('1'), y.count('1'), "still" if x == y else "period 2")
# reduced lattice basis of {(i,j): 4i - 7j = 0 mod 176}
def red(u, v):
    n = lambda w: w[0]**2 + w[1]**2
    while True:
        if n(u) > n(v): u, v = v, u
        m = round((u[0]*v[0] + u[1]*v[1]) / n(u))
        if m == 0: return u, v
        v = (v[0] - m*u[0], v[1] - m*u[1])
print("P176 reduced basis", red((7, 4), (44, 0)))
cr = json.load(open(F + 'crystals.json'))
wit = json.load(open(F + 'witness.json'))
o41 = json.load(open(F + 'orbit41.json'))
half = json.load(open(F + 'halforbit.json'))
pats = []
pats.append({"id": "half", "group": "Density 1/2, no glue", "name": "5 × 5 torus oscillator", "kind": "rect",
             "x": [half["torus"][0], half["torus"][1]],
             "note": "A density-1/2 period-2 oscillator on the 5 × 5 torus from the main paper. Every window is in the allowed list."})
ww = [[None] * 56, [None] * 56]
for t in (0, 1):
    for j in range(8):
        for i in range(14):
            n = (4 * i - 7 * j) % 56
            assert ww[t][n] in (None, wit["x"][t][j][i]); ww[t][n] = wit["x"][t][j][i]
assert all(v is not None for v in ww[0] + ww[1])
pats.append({"id": "witness", "group": "Closure failures", "name": "8 × 14 witness (vertical period 8)", "kind": "word",
             "a": 7, "b": 4, "w": ["".join(map(str, ww[0])), "".join(map(str, ww[1]))], "found": "A1", "strip": "columns",
             "note": "Density exactly 1/2 with vertical period 8, found by the column search. On the 8 × 14 torus 128 of its 224 windows are outside the 1191-window list; their 31 classes give A1. It is also invariant under (7,4)."})
pats.append({"id": "p176", "group": "Closure failures", "name": "Period-176 oscillator in family (7,4)", "kind": "word",
             "a": 7, "b": 4, "w": [x, y], "found": "A2",
             "note": "Density exactly 1/2, invariant under (7,4). 48 of its 352 windows lie outside A1; their 5 classes give A2. Found 5 Nov 2026 by the |a|+|b| = 11 closure run."})
pats.append({"id": "orbit41", "group": "Torus extremes", "name": "41-cell torus orbit", "kind": "word",
             "a": 16, "b": 1, "w": ["".join(map(str, o41["row"][0])), "".join(map(str, o41["row"][1]))],
             "note": "Deficit-1 orbit on the torus ⟨(41,0),(16,1)⟩: 40 live cell-phases of 82, so density 20/41."})
order = ["2,1", "3,1", "3,2", "4,1", "5,1", "5,2", "4,3", "6,1", "7,1", "5,3", "8,1", "7,2", "5,4", "9,1", "7,3"]
for k in order:
    c = cr[k]
    pats.append({"id": "fam" + k.replace(",", ""), "group": "Family minimizers", "name": f"Family ({c['a']},{c['b']}) minimizer",
                 "kind": "word", "a": c["a"], "b": c["b"], "w": [c["w0"], c["w1"]], "kappa": c["kappa"],
                 "note": f"The cycle that attains κ* = {c['kappa'][0]}/{c['kappa'][1]} in family ({c['a']},{c['b']}): the least density loss per glue window."})
data = {"allowed": {"old": sorted(old.tolist()), "A1": sorted(a1x.tolist()), "A2": sorted(a2x.tolist())},
        "counts": counts, "patterns": pats}
json.dump(data, open(sys.argv[1], 'w'), separators=(',', ':'))
print("patterns", len(pats))
