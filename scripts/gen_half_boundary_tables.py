"""Write the data section of GolDensity/HalfBoundary.lean from the stored still-life flow rule.

Reads src/gol_density/data/half_boundary_rule_still.json (flows in quarters, values +-2) and prints:
  PT, NT  : 4096-bit truth tables over the 12-bit edge context (bit k: flow +1/2, resp. -1/2);
  plusL   : the 21 cells of the plus around a cell (the centre 3x3 first, row-major, then the 12
            outer cells), as offsets (row, column);
  nbOptL  : for each plus cell and each neighbour direction k (Matching.dOf order), the index of
            that neighbour in the plus, or none;
  ctxIdxL : for each of the four edges at the centre (H at 0, V at 0, H at (0,-1), V at (-1,0)),
            the plus indices of its 12 context cells, context bit 11 first (Matching.bval order).
The data is not trusted: Lean re-derives every relation it uses by `decide`.
usage: python3 scripts/gen_half_boundary_tables.py > /tmp/hb_data.lean"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
d = json.loads((ROOT / "src/gol_density/data/half_boundary_rule_still.json").read_text())
den = d["den"]
P = N = 0
for k, v in d["flows"].items():
    k, v = int(k), int(v)
    assert 2 * abs(v) == den, "the rule uses only +-1/2"
    if v > 0:
        P |= 1 << k
    else:
        N |= 1 << k
assert P & N == 0

CENTRE = [(r, c) for r in (-1, 0, 1) for c in (-1, 0, 1)]
OUTER = [(r, -2) for r in (-1, 0, 1)] + [(r, 2) for r in (-1, 0, 1)] + \
        [(-2, c) for c in (-1, 0, 1)] + [(2, c) for c in (-1, 0, 1)]
PLUS = CENTRE + OUTER
PI = {p: i for i, p in enumerate(PLUS)}
DOF = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]     # Basic.offsetList
OFFH = [(i // 4 - 1, i % 4 - 1) for i in range(12)]


def ctx(base, transpose):
    cells = [((dc, dr) if transpose else (dr, dc)) for dr, dc in OFFH]
    cells = [(base[0] + a, base[1] + b) for a, b in cells]
    return [PI[c] for c in reversed(cells)]


ctxs = [ctx((0, 0), False), ctx((0, 0), True), ctx((0, -1), False), ctx((-1, 0), True)]
nbopt = [[PI.get((p[0] + a, p[1] + b)) for a, b in DOF] for p in PLUS]


def lean_list(xs):
    return "[" + ", ".join(xs) + "]"


def opt(j):
    return "none" if j is None else f"some {j}"


print(f"def PT : ℕ := {P:#x}\n")
print(f"def NT : ℕ := {N:#x}\n")
print("def plusL : List (ℤ × ℤ) :=\n  " + lean_list(f"({r}, {c})" for r, c in PLUS) + "\n")
print("def nbOptL : List (List (Option ℕ)) :=\n  [" +
      ",\n   ".join(lean_list(opt(j) for j in row) for row in nbopt) + "]\n")
print("def ctxIdxL : List (List ℕ) :=\n  [" + ",\n   ".join(lean_list(str(j) for j in c) for c in ctxs) + "]")
