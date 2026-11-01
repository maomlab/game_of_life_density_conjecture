"""General space-time LP (all periods) on two-layer windows of non-rectangular shape.
Layers t = -1 (lower) and t = 0 (upper, containing the origin); `life` constraints from the lower
to the upper layer wherever both cells are in the window (partial neighbourhoods); transfers along
e1, e2, e3 with maximal supports.  The 3x3x2 window gives 16/31 (Lean-verified).
usage: python3 st_shapes.py [name ...]"""
import sys
from certlib import OFFSETS
from m5_shapes import lp_value, rect


def window(lower, upper):
    W = [(i, j, -1) for (i, j) in lower] + [(i, j, 0) for (i, j) in upper]
    W.sort(key=lambda q: (q[2], q[1], q[0]))
    Ws = set(W)
    cons = []
    for (i, j, t) in W:
        if t == -1 and (i, j, 0) in Ws:
            vis = [o for o in OFFSETS if (i + o[0], j + o[1], -1) in Ws]
            cons.append(('life', (i, j, -1), vis))
    terms = []
    for d in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        sup = [q for q in W if (q[0] + d[0], q[1] + d[1], q[2] + d[2]) in Ws]
        if sup:
            terms.append((d, sup))
    return W, cons, terms


R33 = rect(range(-1, 2), range(-1, 2))
R43 = rect(range(-2, 2), range(-1, 2))
R53 = rect(range(-2, 3), range(-1, 2))
R44 = rect(range(-2, 2), range(-2, 2))
CROSS = R33 + [(-2, 0), (2, 0), (0, -2), (0, 2)]
SHAPES = {
    "3x3 / 3x3": (R33, R33),
    "lower 4x3 / upper 3x3": (R43, R33),
    "lower 3x3 / upper 4x3": (R33, R43),
    "lower 5x3 / upper 3x3": (R53, R33),
    "lower cross13 / upper 3x3": (CROSS, R33),
    "lower 4x4 / upper 3x3": (R44, R33),
}
if __name__ == "__main__":
    for name in sys.argv[1:] or list(SHAPES):
        lo, up = SHAPES[name]
        W, cons, terms = window(lo, up)
        v, N, nv, dt = lp_value(W, cons, terms)
        print(f"{name:28s} |W|={len(W)} patterns={N} vars={nv} LP={v:.9f} "
              f"(16/31={16 / 31:.9f}) {dt:.0f}s", flush=True)
