"""The 8/13 bound as a certificate with diagonal space-time vectors.
Each live cell (v, s) sends 1/13 to each dead neighbour (v+o, s-1) of the previous layer."""
import sys
from fractions import Fraction as F
from certlib import *

O = OFFSETS
W = [(0, 0, 0), (0, 0, -1)] + [(o[0], o[1], -1) for o in O] + [(-o[0], -o[1], 1) for o in O]
cons = [('life', (0, 0, -1), list(O))]
# term for transfer vector g = (o, -1): table on pts [0, g] = [1 if live and g dead]; d = -g
terms = [((-o[0], -o[1], 1), [(0, 0, 0), (o[0], o[1], -1)]) for o in O]
tables = [np.array([0, 1, 0, 0], dtype=np.int64) for _ in O]  # key bit0 = origin, bit1 = g
# NOTE: transfer amount  [P(0)=1 and P(g)=0]  -> key 0b01 = 1
pats = admissible_patterns(W, cons)
idx = {q: k for k, q in enumerate(W)}
D, C = 13, 8
tot = D * ((pats >> idx[(0, 0, 0)]) & 1)
for (d, pts), t in zip(terms, tables):
    tot = tot + t[keys(pats, W, pts, d)] - t[keys(pats, W, pts, (0, 0, 0))]
print("patterns", len(pats), "max", tot.max(), "<= C", C)
assert tot.max() <= C
src = emit_lean("cert813", W, cons, terms, tables, C, D, None,
                "The classical 8/13 bound: every live cell sends 1/13 to each dead neighbour of the previous generation.")
open(sys.argv[1], "w").write(src)
