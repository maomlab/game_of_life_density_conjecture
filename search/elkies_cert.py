"""Certificate for Elkies' theorem: d(S) <= 3 implies density <= 1/2 (3x3 window)."""
import sys
from fractions import Fraction as F
from certlib import *

W = [(i, j, 0) for j in (-1, 0, 1) for i in (-1, 0, 1)]
cons = full_constraints(W, kind=('deg', 3))
terms = [((1, 0, 0), [(i, j, 0) for j in (-1, 0, 1) for i in (-1, 0)]),
         ((0, 1, 0), [(i, j, 0) for j in (-1, 0) for i in (-1, 0, 1)])]
res, pats, offs = solve_lp(W, cons, terms, bound=4)
r = rationalize(W, cons, terms, res.x, offs, pats, F(1, 2))
D, C, tables = r
print("den", D, "c", C, "max|h|", max(abs(t).max() for t in tables))
uk = used_key_sets(W, terms, pats)
src = emit_lean("elkiesCert", W, cons, terms, tables, C, D, uk,
                "Certificate for Elkies' bound: on the 3×3 window, every pattern whose live cells have at most 3 live neighbours satisfies `4 P(0) + Δh₁ + Δh₂ ≤ 2`.")
open(sys.argv[1], "w").write(src)
