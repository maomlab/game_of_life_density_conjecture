"""All-periods certificate on a thin two-layer window: lower layer (t = -1) on a 3 x h0 block, upper
layer (t = 0) on a 3 x h1 block, both centred (the windows of ext/st_shape_gpu.py); `life`
constraints from the lower to the upper layer with partial neighbourhoods; transfers along e1, e2,
e3 with maximal supports; objective: the upper origin.  Checked in Lean by the branch-and-bound
checker of GolDensity/BnB.lean (DCert, as for the bound 0.51123), split into 2^R prefix lemmas over
FILES modules.

Pipeline: the entropy-smoothed dual from ext/st_shape_gpu.py (logs/st_shape_{h0}{h1}_gpu.npy, in
the compressed layout of p2big.index_terms_W) is polished by an interior-point solve on the
near-tight rows in a trust region of radius DELTA (as in p2cert.py), rounded to the grid 1/DEN, and
checked exactly in integers on every admissible pattern; the certified value is the exact maximum,
or CVAL/DEN if that is larger.  Table entries no pattern uses are don't-cares, and the trees are
compressed with the slack C - (each row) as in p2cert.py.
usage: [DELTA=0.002] [CVAL=c] python3 stthin_cert.py h0 h1 DEN OUTDIR R FILES   (run from search/)"""
import os
import pickle
import sys
import time
import numpy as np
import certlib
from certlib import keys, build_tree, factor_table, emit_dcert
from st_shapes import window
from m5_shapes import rect
from incenum import enumerate_admissible
from st_export import lp_solve
from p2cert import compress


def centred(w, h):
    return rect(range(-((w - 1) // 2), w // 2 + 1), range(-((h - 1) // 2), h // 2 + 1))


def leaves(t):
    return 1 if t[0] == 'leaf' else leaves(t[1]) + leaves(t[2])


h0, h1, DEN = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
outdir, R, FILES = sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
NAME, MOD = f"certG3{h0}{h1}", f"CertG3{h0}{h1}"
t0 = time.time()
W, cons, terms = window(centred(3, h0), centred(3, h1))
pats = enumerate_admissible(W, cons)
idx = {q: i for i, q in enumerate(W)}
live = ((pats >> idx[(0, 0, 0)]) & 1).astype(np.int64)
N = len(pats)
K1 = [keys(pats, W, pts, d) for d, pts in terms]
K0 = [keys(pats, W, pts, (0, 0, 0)) for d, pts in terms]
print(f"{NAME}: |W|={len(W)} cons={len(cons)} patterns={N} ({time.time() - t0:.0f}s)", flush=True)

# GPU tables (compressed: entry i of term k belongs to the i-th smallest used key) -> full tables
xs = np.load(f"logs/st_shape_{h0}{h1}_gpu.npy")
full, o = [], 0
for (d, pts), k1, k0 in zip(terms, K1, K0):
    u = np.unique(np.concatenate([k0, k1]))
    tab = np.zeros(1 << len(pts))
    tab[u] = xs[o:o + len(u)]
    o += len(u)
    full.append(tab)
assert o == len(xs)
xg = np.concatenate(full)
offs = np.cumsum([1] + [1 << len(pts) for d, pts in terms])[:-1]


def values(x):
    v = live.astype(np.float64)
    for (d, pts), oo, k1, k0 in zip(terms, offs, K1, K0):
        v = v + x[oo + k1] - x[oo + k0]
    return v


vg = values(np.concatenate([[0.0], xg]))
ub = vg.max()
print(f"  GPU start: max {ub:.7f} ({time.time() - t0:.0f}s)", flush=True)
delta = float(os.environ.get("DELTA", "0.002"))
rows = np.nonzero(vg > ub - 12 * delta)[0]
x, offs2 = lp_solve(W, cons, terms, pats[rows], live[rows], (xg - delta, xg + delta))
assert list(offs2) == list(offs)
v = values(x)
print(f"  trust region {delta}: rows {len(rows)} LP {x[0]:.7f}, full max {v.max():.7f} "
      f"({time.time() - t0:.0f}s)", flush=True)

tabs, used = [], []
for (d, pts), oo, k1, k0 in zip(terms, offs, K1, K0):
    tabs.append(np.round(x[oo:oo + (1 << len(pts))] * DEN).astype(np.int64))
    uu = np.zeros(1 << len(pts), dtype=bool); uu[k1] = True; uu[k0] = True
    used.append(uu)
tot = DEN * live
for tab, k1, k0 in zip(tabs, K1, K0):
    tot = tot + tab[k1] - tab[k0]
Cmax = int(tot.max())
C = max(Cmax, int(os.environ.get("CVAL", "0")))
print(f"  rounded to 1/{DEN}: exact max {Cmax} = {Cmax / DEN:.7f}; certified value {C}/{DEN} "
      f"({time.time() - t0:.0f}s)", flush=True)
before = [leaves(build_tree([int(tb[k]) if uu[k] else None for k in range(len(tb))]))
          for tb, uu in zip(tabs, used)]
slack = C - tot
compress(tabs, K1, K0, used, slack)            # slack-aware tree compression (p2cert.py)
trees = [build_tree([int(tb[k]) if uu[k] else None for k in range(len(tb))])
         for tb, uu in zip(tabs, used)]
print(f"  compression: tree leaves {before} -> {[leaves(t) for t in trees]} "
      f"({time.time() - t0:.0f}s)", flush=True)
# final exact check with the tables as the trees evaluate them
tot = DEN * live
for (d, pts), tr, k1, k0 in zip(terms, trees, K1, K0):
    tb = np.array(factor_table(pts, tr), dtype=np.int64)
    tot = tot + tb[k1] - tb[k0]
assert int(tot.max()) <= C
print(f"  exact check passed: max {int(tot.max())} <= {C} ({time.time() - t0:.0f}s)", flush=True)
pickle.dump({"C": C, "D": DEN, "trees": trees, "x": x}, open(f"logs/{NAME}.pkl", "wb"))
if outdir == "-":
    sys.exit(0)

# Lean data: large trees are split into separate definitions (Lean's recursion limits)
SPLIT = 256
tree_defs = []


def tree_lean_split(t):
    if t[0] == 'leaf':
        val = t[1]
        return f".leaf {val}" if val >= 0 else f".leaf ({val})"
    body = f".node ({tree_lean_split(t[1])}) ({tree_lean_split(t[2])})"
    if leaves(t) > SPLIT:
        name = f"{NAME}_t{len(tree_defs)}"
        tree_defs.append(f"def {name} : VTree := {body}")
        return name
    return body


certlib.tree_lean = tree_lean_split
doc = (f"Certificate for oscillators of every period: lower layer (t = -1) on a 3×{h0} block, "
       f"upper layer (t = 0) on a 3×{h1} block (centred); c / den = {C}/{DEN}.")
src = emit_dcert(NAME, W, cons, terms, trees, C, DEN, doc)
# Lean's memory grows with the size of a module, so the subtree definitions are spread over data
# modules of about CHUNK bytes each, chained by imports (definitions only refer to earlier ones).
CHUNK = int(os.environ.get("CHUNK", "2500000"))
chunks, cur, size = [], [], 0
for d in tree_defs:
    cur.append(d); size += len(d)
    if size >= CHUNK:
        chunks.append(cur); cur, size = [], 0
if cur:
    chunks.append(cur)
prev = "GolDensity.DFS"
for i, ch in enumerate(chunks):
    hdr = (f"import {prev}\n\nset_option maxRecDepth 100000\n\n/-! Certificate data, part {i}, "
           f"for an all-periods bound on the thin window 3×{h0} / 3×{h1} (generated by "
           "`search/stthin_cert.py`). -/\n\n")
    open(os.path.join(outdir, f"{MOD}Data{i}.lean"), "w").write(hdr + "\n".join(ch) + "\n")
    prev = f"GolDensity.Certs.{MOD}Data{i}"
hdr = (f"import {prev}\n\nset_option maxRecDepth 100000\n\n/-! Certificate data for an "
       f"all-periods bound on the thin window 3×{h0} / 3×{h1} (generated by "
       "`search/stthin_cert.py`). -/\n\n")
open(os.path.join(outdir, f"{MOD}Data.lean"), "w").write(hdr + src)
print(f"  data: {len(chunks)} subtree modules, {sum(len(d) for d in tree_defs)} bytes; "
      f"main data module {len(src)} bytes", flush=True)
n = len(W)
per = (1 << R) // FILES
for f in range(FILES):
    lines = ["import GolDensity.BnB", f"import GolDensity.Certs.{MOD}Data", "",
             "set_option maxRecDepth 100000", "",
             f"/-! Kernel-checked branch-and-bound prefix lemmas {f * per}–{(f + 1) * per - 1} "
             f"for `{NAME}` (generated by `search/stthin_cert.py`). -/", ""]
    for k in range(f * per, (f + 1) * per):
        bits = [(k >> (R - 1 - i)) & 1 for i in range(R)]
        lst = ", ".join("true" if b else "false" for b in bits)
        lines += ["set_option maxHeartbeats 0 in",
                  f"theorem {NAME}_p{k} : bdfs {NAME}.base.c {n - R} {R} "
                  f"(applyMPrefix 0 [{lst}] {NAME}.mfactors) = true := by",
                  "  decide +kernel", ""]
    open(os.path.join(outdir, f"{MOD}Bnb{f}.lean"), "w").write("\n".join(lines))
inner = "_ | ⟨_, _⟩"
for i in reversed(range(R)):
    inner = f"_ | ⟨v{i}, {inner}⟩"
comb = [f"theorem {NAME}_bnb : bdfs {NAME}.base.c {NAME}.base.W.length 0 {NAME}.mfactors = true := by",
        f"  show bdfs {NAME}.base.c ({n - R} + {R}) 0 {NAME}.mfactors = true",
        f"  refine bdfs_of_prefixes _ {n - R} {R} 0 _ (fun l hl => ?_)",
        f"  rcases l with {inner} <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega",
        "  " + " <;> ".join(f"cases v{i}" for i in range(R)),
        "  exacts [" + ", ".join(f"{NAME}_p{k}" for k in range(1 << R)) + "]"]
open(os.path.join(outdir, f"{MOD}Combine.txt"), "w").write("\n".join(comb) + "\n")
print(f"wrote {MOD}: {len(tree_defs)} subtree definitions, R={R}, "
      f"files={FILES}, c/den={C}/{DEN}", flush=True)
