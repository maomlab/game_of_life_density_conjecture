import sys
from certlib import *
O = OFFSETS
W = [(0, 0, 0), (0, 0, -1)] + [(o[0], o[1], -1) for o in O] + [(-o[0], -o[1], 1) for o in O]
cons = [('life', (0, 0, -1), list(O))]
terms = [((-o[0], -o[1], 1), [(0, 0, 0), (o[0], o[1], -1)]) for o in O]
tables = [np.array([0, 1, 0, 0], dtype=np.int64) for _ in O]
E = Elim(W, cons, terms, tables, 13)
tot, maxU = E.run(verbose=True)
assert tot <= 8
open(sys.argv[1], "w").write(E.emit("cert813", 8, "The classical 8/13 bound: every live cell sends 1/13 to each dead neighbour of the previous generation."))
