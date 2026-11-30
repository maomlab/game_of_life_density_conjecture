import itertools
from global_check import GADGET, CAP, FLIP, gadget_weight

def orient_count(grid):
    """weighted count of saturated orientations by backtracking over cells in row-major order."""
    R, C = len(grid), len(grid[0])
    # edge ids: h(i,j) = east edge of (i,j); v(i,j) = south edge of (i,j)
    def h(i, j): return ("h", i % R, j % C)
    def v(i, j): return ("v", i % R, j % C)
    cells = [(i, j) for i in range(R) for j in range(C)]
    cell_edges = {(i, j): {"W": h(i, j - 1), "N": v(i - 1, j), "E": h(i, j), "S": v(i, j)} for (i, j) in cells}
    # order edges by first appearance; cell is checkable once all its edges are assigned
    order = []
    for c in cells:
        for p in "WNES":
            e = cell_edges[c][p]
            if e not in order:
                order.append(e)
    pos = {e: k for k, e in enumerate(order)}
    ready = {}
    for c in cells:
        last = max(pos[e] for e in cell_edges[c].values())
        ready.setdefault(last, []).append(c)
    wcache = {}
    def wt(t, ext):
        key = (t, ext)
        if key not in wcache:
            wcache[key] = gadget_weight(t, list(ext))
        return wcache[key]
    bits = {}
    def rec(k):
        if k == len(order):
            return 1, 1
        tot_plain, tot_w = 0, 0
        for b in (0, 1):
            bits[order[k]] = b
            ok, w = True, 1
            for c in ready.get(k, []):
                e = cell_edges[c]
                bb = {p: bits[e[p]] for p in "WNES"}
                if 2 - bb["W"] - bb["N"] + bb["E"] + bb["S"] != CAP[grid[c[0]][c[1]]]:
                    ok = False
                    break
                ext = tuple(p for p in "WNES" if bb[p] ^ (p in FLIP))
                w *= wt(grid[c[0]][c[1]], ext)
            if ok:
                p_, w_ = rec(k + 1)
                tot_plain += p_
                tot_w += w * w_
        del bits[order[k]]
        return tot_plain, tot_w
    return rec(0)
