#!/usr/bin/env python3
"""Print the truth tables `loT`, `hiT` of GolDensity/Matching.lean from the stored matching rule
(src/gol_density/data/matching_rule_deg3.json).  Bit p of loT[k] (hiT[k]): a live cell with
neighbourhood pattern p sends one quarter (two quarters) in direction k."""
from gol_density import hall

F, den = hall.degree3_rule()
assert den == 4
for name, val in (("loT", 1), ("hiT", 2)):
    tabs = [sum(1 << p for p in range(256) if F[p * 8 + k] == val) for k in range(8)]
    print(f"def {name} : List ℕ := [" + ",\n  ".join(hex(t) for t in tabs) + "]")
