"""Glue on cylinders: the exact density cost of glue for period-2 histories of vertical period w.

Such a history is a walk in the column-pair graph of strip/strip2.py (a state is two consecutive
columns, w rows x 2 phases; an edge adds a column and checks the rule on the middle one), as in
p2_critical.py.  Each step contributes one column: wt = its live cell-phases (density = mean wt /
2w) and g = the number of counted windows centred in it (w rows, both phase orders; glue frequency
= mean g / 2w).  As in p2_glue_family.py every question is then an exact maximal-cycle-mean or
minimal-ratio-cycle problem (Bellman-Ford with Dinkelbach updates, integer arithmetic):
  - mode 33: 3x3 windows (one edge per step), counted when glue (allowed set of p2_glue_family.py;
    CYL=2,...,6 adds the windows of the density-1/2 cylinder orbits of those widths);
  - mode fake34: windows equal to a glue pattern of the cheapest fake 3x4 solutions
    (logs/p2_vertex_34.npy), oriented with the 4-cell side along the walk (pairs of consecutive
    edges per step).  This is the orientation of the domain walls of p2_glue_cluster.py, which run
    along the period: a configuration of horizontal period w is transposed to vertical period w;
  - mode fake34x: the same windows with the 4-cell side across the walk (one edge per step);
  - modes 34, 34x: all glue 3x4 windows (3x4 allowed set as for 33, CYL= likewise; EXTRA=file.npy
    adds genuine codes), oriented as fake34 (horizontal period w) and fake34x (vertical period w).
Prints the largest density, the largest glue frequency at density 1/2, the largest glue frequency,
and kappa* = largest kappa with density <= 1/2 - kappa * glue frequency on every history.
usage: [CYL=..] [EXTRA=..] python3 p2_glue_cylinder.py 33|fake34|fake34x|34|34x W [W ...]      (run from search/)"""
import os
import sys
import time
from fractions import Fraction as F
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
sys.path.insert(0, 'strip')
from strip2 import gen_edges
from p2avg_lp import setup
import p2_glue_family as pf


def on_cycles(src, dst):
    """Edges whose endpoints lie in the same strongly connected component."""
    nodes, inv = np.unique(np.r_[src, dst], return_inverse=True)
    s, d = inv[:len(src)], inv[len(src):]
    M = csr_matrix((np.ones(len(s), np.int8), (s, d)), shape=(len(nodes), len(nodes)))
    _, lab = connected_components(M, directed=True, connection='strong')
    return lab[s] == lab[d]


def edge_pairs(src, dst):
    """All (e1, e2) with dst[e1] == src[e2]."""
    states = np.unique(np.r_[src, dst])
    si, so = np.searchsorted(states, dst), np.searchsorted(states, src)
    oo = np.argsort(so, kind='stable')
    co = np.bincount(so, minlength=len(states))
    start = np.r_[0, np.cumsum(co)[:-1]]
    rep = co[si]
    E1 = np.repeat(np.arange(len(src)), rep)
    within = np.arange(len(E1)) - np.repeat(np.cumsum(rep) - rep, rep)
    E2 = oo[np.repeat(start[si], rep) + within]
    return E1, E2


def window_counts(cols, offs, W, w, table, chunk=1 << 22):
    """Per step, the number of windows centred in column offset 0 (all rows, both phase orders)
    whose pattern is marked in table; cols[k] is the column at offset offs[k]."""
    n = len(cols[0])
    g = np.zeros(n, dtype=np.int64)
    at = {o: k for k, o in enumerate(offs)}
    for c0 in range(0, n, chunk):
        C = [c[c0:c0 + chunk] for c in cols]
        for r in range(w):
            for order in (0, 1):
                p = np.zeros(len(C[0]), dtype=np.int64)
                for b, (wi, wj, t) in enumerate(W):     # wi across the walk (rows), wj along it
                    p |= ((C[at[wj]] >> (((t + order) % 2) * w + (r + wi) % w)) & 1) << b
                g[c0:c0 + chunk] += table[p]
    return g


def window_codes(cols, offs, W, w):
    """Per step, the codes of the windows centred in column offset 0: one array per row and phase
    order (2w arrays, one code per step); cols[k] is the column at offset offs[k]."""
    at = {o: k for k, o in enumerate(offs)}
    out = []
    for r in range(w):
        for order in (0, 1):
            p = np.zeros(len(cols[0]), dtype=np.int64)
            for b, (wi, wj, t) in enumerate(W):         # wi across the walk (rows), wj along it
                p |= ((cols[at[wj]] >> (((t + order) % 2) * w + (r + wi) % w)) & 1) << b
            out.append(p)
    return out


def step_graph(w, along4):
    """The steps of a period-2 history on the width-w cylinder: (ns, nd, wt, cols, offs).  One edge
    per step (columns -1, 0, 1), or with along4 a pair of consecutive edges (columns -2 .. 1), for
    windows 4 cells long along the walk; wt = live cell-phases of the centre column."""
    nb = 2 * w
    mask = (1 << nb) - 1
    src, dst = gen_edges(w, 2)
    keep = on_cycles(src, dst)
    src, dst = src[keep], dst[keep]
    A, B, C = src >> nb, src & mask, dst & mask
    pop = np.array([bin(x).count('1') for x in range(1 << nb)], dtype=np.int64)
    if not along4:
        return src, dst, pop[B], [A, B, C], [-1, 0, 1]
    E1, E2 = edge_pairs(src, dst)
    return E1, E2, pop[C[E1]], [A[E1], B[E1], C[E1], C[E2]], [-2, -1, 0, 1]


def report(name, lam, cyc, G, wt, g, w):
    d = F(int(wt[G.e[cyc]].sum()), 2 * w * len(cyc))
    phi = F(int(g[G.e[cyc]].sum()), 2 * w * len(cyc))
    print(f"  {name}: cycle of length {len(cyc)}, density {d} ({float(d):.6f}), glue {phi} "
          f"({float(phi):.4f})", flush=True)


def main():
    mode = sys.argv[1]
    t0 = time.time()
    if mode == '33':
        cyl = [int(v) for v in os.environ['CYL'].split(',')] if os.environ.get('CYL') else ()
        W, ok, adm = pf.allowed_table(cyl)
        print(f"3x3: {int(ok.sum())} allowed windows{f' (cylinders {cyl} added)' if cyl else ''}", flush=True)
        table = ~ok
    elif mode in ('34', '34x'):
        cyl = [int(v) for v in os.environ['CYL'].split(',')] if os.environ.get('CYL') else ()
        W, ok, adm = pf.allowed_table(cyl, 3, 4)
        if os.environ.get('EXTRA'):
            ok[np.load(os.environ['EXTRA'])] = True
        print(f"3x4: {int(ok.sum())} allowed windows{f' (cylinders {cyl} added)' if cyl else ''}", flush=True)
        table = ~ok
    else:
        W, _, _ = setup(3, 4)
        v = np.load('logs/p2_vertex_34.npy')
        table = np.zeros(1 << len(W), dtype=bool)
        table[v[v[:, 2] == 1, 0]] = True
    for w in (int(a) for a in sys.argv[2:]):
        along4 = mode in ('fake34', '34')            # steps = edge pairs, else edges
        ns, nd, wt, cols, offs = step_graph(w, along4)
        Wa = W if mode == '33' or along4 else [(wj, wi, t) for (wi, wj, t) in W]
        g = window_counts(cols, offs, Wa, w, table)
        print(f"w={w}, {mode}: {len(ns)} steps on cycles, counted windows on {np.mean(g > 0):.3f} of them "
              f"({time.time() - t0:.0f}s)", flush=True)
        G = pf.Graph(ns, nd)
        lw, lg = wt[G.e], g[G.e]
        lam, cyc, _ = G.max_mean(lw)
        report(f"largest density {lam / (2 * w)}", lam, cyc, G, wt, g, w)
        assert lam <= w
        _, h = G.positive_cycle(lw - w)
        tight = np.zeros(len(ns), dtype=bool)
        tight[G.e[lw - w + h[G.src] - h[G.dst] == 0]] = True
        T = pf.Graph(ns, nd, tight)
        if not T.empty:
            lam, cyc, _ = T.max_mean(g[T.e])
            report(f"largest glue frequency at density 1/2: {lam / (2 * w)}", lam, cyc, T, wt, g, w)
        lam, cyc, _ = G.max_mean(lg)
        report(f"largest glue frequency {lam / (2 * w)}", lam, cyc, G, wt, g, w)
        if lam > 0:
            # kappa* = min over cycles with glue of sum(w - wt) / sum(g), by Dinkelbach
            kap = F(int((w - lw[cyc]).sum()), int(lg[cyc].sum()))
            while True:
                c, _ = G.positive_cycle(kap.denominator * (lw - w) + kap.numerator * lg)
                if c is None:
                    break
                cyc, kap = c, F(int((w - lw[c]).sum()), int(lg[c].sum()))
            report(f"kappa* = {kap} = {float(kap):.6f}, attained", kap, cyc, G, wt, g, w)
        print(f"  ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main()
