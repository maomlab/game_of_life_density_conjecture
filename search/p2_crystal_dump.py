"""The equality cases of every family, as words: for p2_crystal_structure.py and the article.

For each family (p2_family_core.py) with its exact kappa* = p/q and certificate potential, the
tight edges (reduced cost 0) form strongly connected components: the glue crystals and the
glue-free density-1/2 histories that attain the bound.  One cycle of each component is written
(both phase words and the glue count per position; a glue cycle when there is one) to OUT, with the
component's size, whether it carries glue, and whether it also contains a glue-free cycle (then
walks that alternate between the crystal and a density-1/2 history attain the bound too).
usage: python3 p2_crystal_dump.py OUT A,B [A,B ...]   (run from search/)"""
import json
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
import p2_glue_family as pf
from p2_family_core import tables, debruijn_core
from p2_kappa_glue import kappa_cycle


def main():
    out = sys.argv[1]
    W, ok, adm = tables()
    res = {}
    for arg in sys.argv[2:]:
        a, b = (int(v) for v in arg.split(','))
        src, dst, wt, g, U, V, r = debruijn_core(a, b, W, ok, adm)
        G = pf.Graph(src, dst)
        lw, lg = wt[G.e], g[G.e]
        kap, _ = kappa_cycle(G, lw, lg, 1)
        p, q = kap.numerator, kap.denominator
        c, h = G.positive_cycle(q * (lw - 1) + p * lg)
        assert c is None
        h = -np.asarray(h, dtype=np.int64)
        red = q * (1 - lw) - p * lg + h[G.src] - h[G.dst]
        assert (red >= 0).all()
        t = red == 0
        n = len(G.nodes)
        _, lab = connected_components(csr_matrix((np.ones(int(t.sum())), (G.src[t], G.dst[t])),
                                                 shape=(n, n)), directed=True, connection='strong')
        comps = []
        for cc in np.unique(lab[G.src[t & (lab[G.src] == lab[G.dst])]]):
            e = np.flatnonzero(t & (lab[G.src] == cc) & (lab[G.dst] == cc))
            has_glue = bool(lg[e].any())
            # a glue-free cycle inside a component with glue: mixtures are extremal too
            free = e[lg[e] == 0]
            free_cycle = False
            if has_glue and len(free):
                fs, fd = G.src[free], G.dst[free]
                nodes = np.unique(np.r_[fs, fd])
                keep = np.ones(len(free), dtype=bool)
                while True:                      # trim to the part of the free edges on cycles
                    live = np.isin(fs, fd[keep]) & np.isin(fd, fs[keep]) & keep
                    if (live == keep).all():
                        break
                    keep = live
                free_cycle = bool(keep.any())
            nxt = {}
            for k in e[np.argsort(-lg[e], kind='stable')]:      # prefer glue edges: the crystal
                nxt.setdefault(int(G.src[k]), int(k))
            k = int(e[0])
            seen, path = {}, []
            while int(G.src[k]) not in seen:
                seen[int(G.src[k])] = len(path)
                path.append(k)
                k = nxt[int(G.dst[k])]
            cyc = path[seen[int(G.src[k])]:]
            E = G.e[cyc]
            comps.append({"states": int(len(np.unique(np.r_[G.src[e], G.dst[e]]))), "edges": int(len(e)),
                          "has_glue": has_glue, "free_cycle": free_cycle,
                          "w0": "".join(str(int((U[x] >> r) & 1)) for x in E),
                          "w1": "".join(str(int((V[x] >> r) & 1)) for x in E),
                          "glue": "".join(str(int(g[x])) for x in E)})
        res[f"{a},{b}"] = {"a": a, "b": b, "kappa": [p, q], "comps": comps}
        print(f"({a},{b}): kappa* = {kap}; components " +
              ", ".join(f"{c['states']}/{c['edges']}{'g' if c['has_glue'] else ''}{'+free' if c['free_cycle'] else ''}"
                        for c in comps), flush=True)
        json.dump(res, open(out, "w"))


if __name__ == '__main__':
    main()
