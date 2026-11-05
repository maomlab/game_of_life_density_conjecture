"""The kappa* bound of a translation family, with its certificate and its equality cases.

In the family of a primitive (a, b) (p2_glue_family.py; 3x3 windows, allowed set closed under the
kappa* minimizers, logs/p2_extra_allowed_33.npy) a periodic history is a cycle of the de Bruijn graph,
with wt live cell-phases (of 2) and g glue windows (of 2) per edge.  kappa* = p/q is the largest kappa
with sum(1 - wt) >= kappa sum(g) on every cycle (p2_kappa_glue.py).  Printed:
  - the minimizing cycle: both phase words along d = b i - a j, the glue per position, a planar patch;
  - the certificate: an integer potential h on the states with
        q (1 - wt) - p g + h(u) - h(v) >= 0   on every edge u -> v,
    checked edge by edge in integer arithmetic (summed over a cycle it is the bound);
  - the equality cases: the strongly connected components of the tight edges (reduced cost 0),
    with their density and glue, and the cheapest junction between them (shortest reduced-cost
    path, in units of 1/q cell-phase; None: no path in the family graph).
usage: python3 p2_kappa_family_cert.py A,B [A,B ...]      (default 3,1; run from search/)
CORE=1: build only the states on bi-infinite walks (p2_family_core.py; needed for |a| + |b| >= 8).
EXTRA_ALLOWED=file.npy: also allow these window codes (e.g. the vertical-period-8 closure)."""
import os
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, dijkstra
import p2_glue_family as pf
from p2_kappa_glue import kappa_cycle


def main():
    core = bool(int(os.environ.get('CORE', '0')))
    if core:
        import p2_family_core as fc
        W, ok, adm = fc.tables()
    else:
        W, ok, adm = pf.allowed_table((2, 3, 4, 5, 6))
        ok[np.load('logs/p2_extra_allowed_33.npy')] = True
    if os.environ.get('EXTRA_ALLOWED'):
        ok = ok.copy()
        ok[np.load(os.environ['EXTRA_ALLOWED'])] = True
    print(f"3x3: {int(ok.sum())} allowed windows (closed set)", flush=True)
    for arg in sys.argv[1:] or ['3,1']:
        a, b = (int(v) for v in arg.split(','))
        src, dst, wt, g, U, V, r = (fc.debruijn_core if core else pf.debruijn)(a, b, W, ok, adm)
        G = pf.Graph(src, dst)
        n, lw, lg = len(G.nodes), wt[G.e], g[G.e]
        kap, cyc = kappa_cycle(G, lw, lg, 1)
        p, q = kap.numerator, kap.denominator
        E = G.e[cyc]
        L = len(E)
        w0 = [(int(U[k]) >> r) & 1 for k in E]
        w1 = [(int(V[k]) >> r) & 1 for k in E]
        print(f"family ({a},{b}): {n} states, {len(G.e)} edges on cycles; kappa* = {kap}", flush=True)
        print(f"  minimizer: period {L} along d = {b}i - {a}j, live {sum(w0)} + {sum(w1)} of {2 * L}, "
              f"glue {int(g[E].sum())} of {2 * L} windows", flush=True)
        print(f"    phase 0  {''.join(map(str, w0))}\n    phase 1  {''.join(map(str, w1))}\n"
              f"    glue     {''.join(str(int(x)) for x in g[E])}", flush=True)
        for j in range(5, -1, -1):
            print("    " + "   ".join("".join("#" if wd[(b * i - a * j) % L] else "." for i in range(2 * L))
                                     for wd in (w0, w1)), flush=True)
        c, h = G.positive_cycle(q * (lw - 1) + p * lg)
        assert c is None
        h = -np.asarray(h, dtype=np.int64)            # positive_cycle's potential has the other sign
        h -= h.min()
        red = q * (1 - lw) - p * lg + h[G.src] - h[G.dst]
        assert (red >= 0).all()
        print(f"  certificate: potential with values in [{h.min()}, {h.max()}]; "
              f"{q}(1 - wt) - {p} g + h(u) - h(v) >= 0 on all {len(red)} edges (checked)", flush=True)
        t = red == 0
        M = csr_matrix((np.ones(int(t.sum())), (G.src[t], G.dst[t])), shape=(n, n))
        _, lab = connected_components(M, directed=True, connection='strong')
        crit = t & (lab[G.src] == lab[G.dst])
        comps = []
        for cc in np.unique(lab[G.src[crit]]):
            e = np.flatnonzero(crit & (lab[G.src] == cc))
            comps.append(np.unique(np.r_[G.src[e], G.dst[e]]))
            print(f"  equality component C{len(comps) - 1}: {len(comps[-1])} states, {len(e)} edges, "
                  f"{'glue' if lg[e].any() else 'no glue'}", flush=True)
        key = G.src.astype(np.int64) * n + G.dst
        o = np.argsort(key, kind='stable')
        ku, st = np.unique(key[o], return_index=True)
        R = csr_matrix((np.minimum.reduceat(red[o], st) + 1e-9, (ku // n, ku % n)), shape=(n, n))
        print(f"  cheapest junction Ci -> Cj (units of 1/{q} cell-phase; None: no path):", flush=True)
        for i, ci in enumerate(comps):
            D = dijkstra(R, directed=True, indices=ci, min_only=True)    # distance from C_i
            row = []
            for j, cj in enumerate(comps):
                x = D[cj].min()
                row.append('-' if i == j else (str(round(float(x))) if np.isfinite(x) else 'None'))
            print("    " + " ".join(f"{v:>5}" for v in row), flush=True)


if __name__ == '__main__':
    main()
