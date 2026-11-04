"""Where a glue crystal pays: integrality, slips and the glue capacity of tight paths.

In a family (p2_family_core.py) let h0 be an integer potential of the density bound:
red0 = (1 - wt) + h0(u) - h0(v) >= 0 on every edge (heaviest-walk potential of wt - 1).  On a cycle
the red0 sum to the deficit, and they are integers, so a cycle with deficit d has at most d edges
with red0 > 0 ("slips"); the rest of it runs along tight edges (red0 = 0), which locally look like
density 1/2.  The tight cycles are the density-1/2 histories and carry no glue, so the tight graph
minus its cycles is acyclic and

    Gmax = the most glue on a path of tight edges

is finite.  Every cycle with deficit d splits into at most d tight paths and d slips, hence
glue <= d (Gmax + 2) and kappa* >= 1 / (Gmax + 2): the cost of glue is a closure effect, and
kappa > 0 for all families at once would follow from a uniform bound on Gmax.  Printed per family:
kappa*, the minimizer's slips and the glue between them, Gmax, and the bound.
usage: python3 p2_glue_capacity.py A,B [A,B ...]   (run from search/)"""
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
import p2_glue_family as pf
from p2_family_core import tables, debruijn_core
from p2_kappa_glue import kappa_cycle


def longest_glue_path(n, s, d, g):
    """Most glue on a path of the graph (n nodes, edges s -> d with glue g), whose cycles carry no
    glue: Bellman-Ford for the longest path, which converges since no cycle has positive weight."""
    best = np.zeros(n, dtype=np.int64)
    for it in range(1 << 20):
        cand = best[s] + g
        new = best.copy()
        np.maximum.at(new, d, cand)
        if (new == best).all():
            return int(best.max()), it
        best = new
    raise RuntimeError


def main():
    W, ok, adm = tables()
    for arg in sys.argv[1:]:
        a, b = (int(v) for v in arg.split(','))
        src, dst, wt, g, U, V, r = debruijn_core(a, b, W, ok, adm)
        G = pf.Graph(src, dst)
        lw, lg = wt[G.e], g[G.e]
        kap, cyc = kappa_cycle(G, lw, lg, 1)
        c, h = G.positive_cycle(lw - 1)
        assert c is None
        h0 = -np.asarray(h, dtype=np.int64)
        red0 = (1 - lw) + h0[G.src] - h0[G.dst]
        assert (red0 >= 0).all()
        t = red0 == 0
        n = len(G.nodes)
        _, lab = connected_components(csr_matrix((np.ones(int(t.sum())), (G.src[t], G.dst[t])),
                                                 shape=(n, n)), directed=True, connection='strong')
        incyc = t & (lab[G.src] == lab[G.dst])
        assert not lg[incyc].any(), "a tight cycle carries glue"
        Gmax, it = longest_glue_path(n, G.src[t], G.dst[t], lg[t])
        # the minimizer: its slips and the glue on the tight runs between them
        rc, gc = red0[cyc], lg[cyc]
        slips = np.flatnonzero(rc > 0)
        runs = []
        if len(slips):
            for i, s0 in enumerate(slips):
                s1 = slips[(i + 1) % len(slips)]
                idx = np.arange(s0 + 1, s1 if s1 > s0 else s1 + len(cyc)) % len(cyc)
                runs.append(int(gc[idx].sum()))
        print(f"({a},{b}): kappa* = {kap} (1/kappa* = {kap.denominator / kap.numerator:.1f}); "
              f"minimizer: period {len(cyc)}, deficit {int(rc.sum())}, slips {len(slips)} "
              f"(red0 {rc[slips].tolist()}), glue on slips {int(gc[slips].sum())}, "
              f"glue on the tight runs {runs}; Gmax = {Gmax} ({it} rounds): "
              f"kappa* >= 1/{Gmax + 2}", flush=True)


if __name__ == '__main__':
    main()
