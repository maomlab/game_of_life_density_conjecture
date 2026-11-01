"""LP values for arbitrary space-time window shapes.  Sub-windows W_i = {q : q + e_i in W}.
All exact life constraints supported by the window (+ partial ones if --partial)."""
import sys
from certlib import *

def shape_setup(W, partial=False):
    Ws = set(W)
    cons = []
    for b in W:
        if add(b, (0, 0, 1)) not in Ws:
            continue
        vis = [o for o in OFFSETS if add(b, (o[0], o[1], 0)) in Ws]
        if len(vis) < 8 and not partial:
            continue
        cons.append(('life', b, vis))
    terms = []
    for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        pts = sorted([q for q in W if add(q, e) in Ws], key=lambda q: (q[2], q[1], q[0]))
        if pts:
            terms.append((e, pts))
    return cons, terms

SHAPES = {
    "3x3x2": [(i, j, t) for t in (-1, 0) for j in (-1, 0, 1) for i in (-1, 0, 1)],
    "3x3x2+c": [(i, j, t) for t in (-1, 0) for j in (-1, 0, 1) for i in (-1, 0, 1)] + [(0, 0, 1)],
    "3x3x2+plus": [(i, j, t) for t in (-1, 0) for j in (-1, 0, 1) for i in (-1, 0, 1)] + [(0, 0, 1), (1, 0, 1), (-1, 0, 1), (0, 1, 1), (0, -1, 1)],
    "3x3+4x3": [(i, j, -1) for j in (-1, 0, 1) for i in (-1, 0, 1)] + [(i, j, 0) for j in (-1, 0, 1) for i in (-1, 0, 1, 2)],
    "3x4+3x4": [(i, j, t) for t in (-1, 0) for j in (-1, 0, 1, 2) for i in (-1, 0, 1)],
}

if __name__ == "__main__":
    name = sys.argv[1]
    partial = "--partial" in sys.argv
    W = sorted(SHAPES[name], key=lambda q: (q[2], q[1], q[0]))
    cons, terms = shape_setup(W, partial)
    x, pats, offs, A, val = solve_lp_ipm(W, cons, terms, value_pt=(0, 0, 0), bound=30.0, verbose=False)
    print(f"RESULT shape {name} |W|={len(W)} partial={partial} constraints={len(cons)} patterns={len(pats)}: LP value {x[0]:.9f}", flush=True)
