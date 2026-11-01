"""Lean data for the forbidden-window theorem (GolDensity/Period2Forbid.lean): on the 3x3 pair window,
period-2 oscillators that avoid the mixed 3x3 windows of the oscillators on the tori <(5,0),(2,5)>
and <(5,0),(2,4)> have density at most 1/2.

The exact certificate of p2_forbid.py (EXACT=1; logs/p2_forbid_33_212_92_exact.pkl or
logs/p2_forbid_33_exact.pkl) proves L*(P0(0) + P1(0)) + sum of e1, e2 transfers <= L on every admissible
pattern that is not forbidden.  As a GCert (GolDensity/General.lean, s = (0, 0)) this becomes
  den * P0(0) + [e1, e2 transfers] + [e3 transfer h(a) = L*a on the origin] + extra <= c
with den = 2L, c = L, and one extra factor on all 18 window cells equal to -M on the forbidden
patterns and 0 elsewhere (M = 10 den, above the largest excess 9.79 den of a forbidden pattern).  The extra tree only
collapses all-zero subtrees, so its nonzero leaves sit at depth 18 and spell out the forbidden
patterns; the list `p2forbidden` of those patterns is written to the data module as well.
usage: python3 p2forbid_cert.py OUTDIR R FILES [COLS ROWS IDS]      (run from search/)
(default 3 3 212,92; other windows use the names certP2F{COLS}{ROWS} and p2forbidden{COLS}{ROWS})"""
import os
import pickle
import sys
import numpy as np
import certlib
from certlib import keys, factor_table, emit_dcert, PEN
from p2_coboundary import orbits, unfold, life, offsets

outdir, R, FILES = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
k, l = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (3, 3)
IDS = [int(t) for t in sys.argv[6].split(',')] if len(sys.argv) > 6 else [212, 92]
tag = "" if (k, l) == (3, 3) else f"{k}{l}"
NAME, MOD, FLIST = f"certP2F{tag}", f"CertP2F{tag}", f"p2forbidden{tag}"
pkl = f"logs/p2_forbid_{k}{l}_{'_'.join(map(str, IDS))}_exact.pkl"
if not os.path.exists(pkl) and (k, l) == (3, 3):
    pkl = "logs/p2_forbid_33_exact.pkl"
d = pickle.load(open(pkl, "rb"))
W, cons, terms, offs, hx, L = d["W"], d["cons"], d["terms"], d["offs"], d["h"], d["L"]
assert d["c"] == 1 and W == sorted(W, key=lambda q: (q[2], q[1], q[0]))
n = len(W)
idx = {q: k for k, q in enumerate(W)}
pats = certlib.admissible_patterns(W, cons)
P0 = (pats >> idx[(0, 0, 0)]) & 1
P1 = (pats >> idx[(0, 0, 1)]) & 1

# the forbidden patterns: mixed windows of the given orbits (p2_forbid.py)
syms = offsets(k, l)
nc = k * l
orbs = list(orbits(32, periods=(2,)))
forb = set()
for oid in IDS:
    a, b, s, xx = orbs[oid]
    Z0 = unfold(a, b, s, xx, 48); Z1 = life(Z0)
    vy, vx = np.mgrid[0:b, 0:a]; vy = vy.ravel() + 8; vx = vx.ravel() + 8
    for Za, Zb in ((Z0, Z1), (Z1, Z0)):
        for off in syms:
            yy = vy[:, None] + off[None, :, 1]; xs = vx[:, None] + off[None, :, 0]
            Pm = np.concatenate([Za[yy, xs], Zb[yy, xs]], axis=1).astype(np.int64)
            forb |= set((Pm << np.arange(2 * nc, dtype=np.int64)).sum(axis=1).tolist())
half = (1 << nc) - 1
forb = sorted(c for c in forb if (c & half) != (c >> nc) and ((c & half) ^ (c >> nc)) != half)
print(f"{len(forb)} forbidden patterns; {len(pats)} admissible", flush=True)

# integer tables of the e1, e2 transfers; the e3 transfer; the objective 2L * P0(0)
trees, tot = [], 2 * L * P0 + L * (P1 - P0)
for (dd, pts), o in zip(terms, offs):
    k1, k0 = keys(pats, W, pts, dd), keys(pats, W, pts, (0, 0, 0))
    used = set(k1.tolist()) | set(k0.tolist())
    full = [None] * (1 << len(pts))
    for kk in used:
        v = hx[o + kk - 1] * L
        assert v.denominator == 1
        full[kk] = int(v)
    tr = certlib.build_tree(full)
    trees.append(tr)
    dense = factor_table(pts, tr)
    tot = tot + np.array([dense[x] - dense[y] for x, y in zip(k1, k0)], dtype=object)
terms = list(terms) + [((0, 0, 1), [(0, 0, 0)])]
trees.append(('node', ('leaf', 0), ('leaf', L)))
C, D = L, 2 * L
isf = np.isin(pats, np.array(forb, dtype=np.int64))
assert max(tot[~isf]) <= C, "certificate fails on an allowed pattern"
Mneed = int(max(tot[isf]) - C)
KPEN = -(-Mneed // D)                         # smallest integer K with K * den >= the largest excess
M = KPEN * D                                  # density <= 1/2 + KPEN * (frequency of forbidden windows)
print(f"c/den = {C}/{D} = 1/2; largest excess of a forbidden pattern {Mneed} = {Mneed / D:.4f} * den; "
      f"penalty M = {KPEN} * den", flush=True)


def build_nz(codes, bit):
    """Trie of the forbidden codes (bit `bit` decides at this level): -M at full depth, all-zero
    subtrees collapsed to a leaf 0."""
    if not codes:
        return ('leaf', 0)
    if bit == n:
        return ('leaf', -M)
    return ('node', build_nz([c for c in codes if not (c >> bit) & 1], bit + 1),
            build_nz([c for c in codes if (c >> bit) & 1], bit + 1))


fset = set(forb)
xtree = build_nz(forb, 0)
tot2 = tot + np.where(isf, -M, 0).astype(object)
assert max(tot2) <= C
print(f"exact check with the extra factor: max {max(tot2)} <= {C}", flush=True)

# Lean data: the GCert and the forbidden list
# Large trees exceed Lean's elaboration limits as single literals: for windows beyond 3x3, subtrees
# with more than SPLIT leaves become separate definitions (as in stthin_cert.py).
SPLIT = 256
tree_defs = []


def leaves(t):
    return 1 if t[0] == 'leaf' else leaves(t[1]) + leaves(t[2])


def tree_lean_split(t):
    if t[0] == 'leaf':
        v = t[1]
        return f".leaf {v}" if v >= 0 else f".leaf ({v})"
    body = f".node ({tree_lean_split(t[1])}) ({tree_lean_split(t[2])})"
    if leaves(t) > SPLIT:
        nm = f"{NAME}_t{len(tree_defs)}"
        tree_defs.append(f"def {nm} : VTree := {body}")
        return nm
    return body


if tag:
    certlib.tree_lean = tree_lean_split
src = emit_dcert(NAME, W, cons, terms, trees, C, D,
                 f"Period-2 certificate on the {k}×{l} pair window with the forbidden mixed windows of "
                 f"{ {2: 'two', 3: 'three', 4: 'four', 5: 'five'}.get(len(IDS), len(IDS)) } oscillators "
                 f"penalised by an extra factor; c / den = {C}/{D} = 1/2.")
i = src.index(f"def {NAME} : DCert where")
j = src.index("  pen := [", i)
src = (src[:i] + f"def {NAME} : GCert where\n  base := {NAME}Base\n  s := (0, 0)\n"
       f"  extra := [⟨[{', '.join(map(str, range(n)))}], {NAME}_xtree⟩]\n" + src[j:])
xt = f"def {NAME}_xtree : VTree := {certlib.tree_lean(xtree)}\n"
if tag:
    xt = "\n".join(tree_defs) + "\n\n" + xt


def blist(code):
    return "[" + ", ".join("true" if (code >> k) & 1 else "false" for k in range(n)) + "]"


tl = [f"`⟨({orbs[o][0]},0),({orbs[o][2]},{orbs[o][1]})⟩`" for o in IDS]
tori = " and ".join(tl) if len(tl) <= 2 else ", ".join(tl[:-1]) + " and " + tl[-1]
fl = (f"/-- The forbidden patterns: the mixed windows of the {k}×{l} pair window (bit `k` = window cell "
      "`k`, phase 0 then phase 1, rows from the bottom) of the period-2 oscillators on the tori "
      f"{tori}, in all orientations and both phase orders. -/\n"
      f"def {FLIST} : List (List Bool) := [\n  " + ",\n  ".join(blist(c) for c in forb) + "]\n")
hdr = ("import GolDensity.General\n\nset_option maxRecDepth 100000\n\n/-! Certificate data for the "
       "forbidden-window theorem for period 2 (generated by `search/p2forbid_cert.py`). -/\n\n")
open(os.path.join(outdir, f"{MOD}Data.lean"), "w").write(hdr + xt + "\n" + fl + "\n" + src)
per = (1 << R) // FILES
for f in range(FILES):
    lines = ["import GolDensity.General", f"import GolDensity.Certs.{MOD}Data", "",
             "set_option maxRecDepth 100000", "",
             f"/-! Branch-and-bound prefix lemmas {f * per}–{(f + 1) * per - 1} for `{NAME}`. -/", ""]
    for k in range(f * per, (f + 1) * per):
        bits = ", ".join("true" if (k >> (R - 1 - i)) & 1 else "false" for i in range(R))
        lines += ["set_option maxHeartbeats 0 in",
                  f"theorem {NAME}_p{k} : bdfs {NAME}.base.c {n - R} {R} "
                  f"(applyMPrefix 0 [{bits}] {NAME}.mfactors) = true := by", "  decide +kernel", ""]
    open(os.path.join(outdir, f"{MOD}Bnb{f}.lean"), "w").write("\n".join(lines))
inner = "_ | ⟨_, _⟩"
for i in reversed(range(R)):
    inner = f"_ | ⟨v{i}, {inner}⟩"
comb = "\n".join([
    f"theorem {NAME}_bnb : bdfs {NAME}.base.c {NAME}.base.W.length 0 {NAME}.mfactors = true := by",
    f"  show bdfs {NAME}.base.c ({n - R} + {R}) 0 {NAME}.mfactors = true",
    f"  refine bdfs_of_prefixes _ {n - R} {R} 0 _ (fun l hl => ?_)",
    f"  rcases l with {inner} <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega",
    "  " + " <;> ".join(f"cases v{i}" for i in range(R)),
    "  exacts [" + ", ".join(f"{NAME}_p{k}" for k in range(1 << R)) + "]"]) + "\n"
open(os.path.join(outdir, f"{MOD}Combine.txt"), "w").write(comb)
print(f"wrote {MOD}: R={R}, files={FILES}", flush=True)
