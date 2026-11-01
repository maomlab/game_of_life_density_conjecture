"""M5: does each phase of a period-2 oscillator have density <= 1/2?
Pairs (x, x1 = life x) with life x1 = x.  Window: k x l cells, two layers (t = 0: x, t = 1: x1).
Constraints: life from layer 0 to 1, and 'lifew' from layer 1 back to layer 0 (period 2).
Value: x at origin.  Terms: spatial shifts only."""
import sys
from fractions import Fraction as F
from certlib import *

def setup(k, l, partial=True):
    cells = [(i, j) for j in range(l) for i in range(k)]
    oi, oj = k // 2, l // 2
    W = [(i - oi, j - oj, t) for t in (0, 1) for (i, j) in cells]
    Ws = set(W)
    cons = []
    for (i, j, t) in W:
        vis = [o for o in OFFSETS if (i + o[0], j + o[1], t) in Ws]
        if not partial and len(vis) < 8:
            continue
        cons.append(('life' if t == 0 else 'lifew', (i, j, t), vis))
    terms = [((1, 0, 0), [q for q in W if q[0] < k - 1 - oi]),
             ((0, 1, 0), [q for q in W if q[1] < l - 1 - oj])]
    return W, cons, terms

if __name__ == "__main__":
    k, l = int(sys.argv[1]), int(sys.argv[2])
    W, cons, terms = setup(k, l, partial=True)
    x, pats, offs, A, val = solve_lp_ipm(W, cons, terms, bound=20)
    print("M5 window", k, l, "LP value", x[0])
