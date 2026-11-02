"""Walls between density-1/2 histories: the exact cost of every wall on cylinders and in families.

On the width-w cylinder (p2_glue_cylinder.py) and in the family of a primitive (a, b)
(p2_glue_family.py) a period-2 history is a walk in a finite graph; each step adds 2m cell-phases
(m = w on the cylinder, m = 1 in a family) of which wt are live, so its deficit is m - wt.  The
heaviest-walk potential h gives reduced costs r = m - wt - h(u) + h(v) >= 0, and the deficit of a
cycle is the sum of r over it.  The density-1/2 histories are the cycles of the critical graph
(edges with r = 0 inside strongly connected components of the r = 0 subgraph); its components are
the ground states.  A history of density below 1/2 leaves the critical graph, and each excursion
from a component C to a component C' is a wall costing at least D(C, C'), the shortest path in r
from C to C' (leaving the critical graph when C = C').  Printed: the components (states, edges,
growth rate, one cycle as phase-0 / phase-1 words or columns), the cheapest wall of each kind, and
the cheapest wall per unit length (w on the cylinder, |(a, b)| in a family, where a wall is a line
along (a, b) repeated with that period).
usage: python3 p2_walls.py cyl W [W ...] | fam A,B [A,B ...]      (run from search/)"""
import sys
import time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, dijkstra
sys.path.insert(0, 'strip')
from strip2 import gen_edges
import p2_glue_family as pf
import p2_glue_cylinder as pc

K = 1 << 22          # dijkstra weights r * K + 1: zero-cost edges stay edges, path length < K


def walls(src, dst, wt, m, show):
    G = pf.Graph(src, dst)
    lw = wt[G.e]
    _, h = G.positive_cycle(lw - m)
    r = (m - lw) - h[G.src] + h[G.dst]
    assert (r >= 0).all()
    n = len(G.nodes)
    t = r == 0
    M = csr_matrix((np.ones(int(t.sum()), np.int8), (G.src[t], G.dst[t])), shape=(n, n))
    _, lab = connected_components(M, directed=True, connection='strong')
    crit = t & (lab[G.src] == lab[G.dst])
    comps = np.unique(lab[G.src[crit]])
    # min r over parallel edges, then reversed weighted graph for distances *to* a component
    key = G.src.astype(np.int64) * n + G.dst
    o = np.argsort(key, kind='stable')
    ku, st = np.unique(key[o], return_index=True)
    rmin = np.minimum.reduceat(r[o], st)
    us, vs = ku // n, ku % n
    R = csr_matrix((rmin * float(K) + 1, (vs, us)), shape=(n, n))
    info = []
    for c in comps:
        e = np.flatnonzero(crit & (lab[G.src] == c))
        nodes = np.unique(np.r_[G.src[e], G.dst[e]])
        rho = float('nan')
        if len(nodes) <= 1500:
            loc = {v: i for i, v in enumerate(nodes.tolist())}
            A = np.zeros((len(nodes), len(nodes)))
            for a_, b_ in zip(G.src[e].tolist(), G.dst[e].tolist()):
                A[loc[a_], loc[b_]] += 1
            rho = max(abs(np.linalg.eigvals(A)))
        # one cycle of the component: follow its edges from a node until a node repeats
        out = {}
        for k in e.tolist():
            out.setdefault(int(G.src[k]), k)
        v, seen, path = int(G.src[e[0]]), {}, []
        while v not in seen:
            seen[v] = len(path)
            path.append(out[v])
            v = int(G.dst[out[v]])
        cyc = G.e[np.array(path[seen[v]:])]
        info.append((c, nodes, len(e), rho, cyc))
    print(f"  {len(info)} ground-state components (critical graph); reduced costs on {n} states", flush=True)
    for i, (c, nodes, ne, rho, cyc) in enumerate(info):
        print(f"  C{i}: {len(nodes)} states, {ne} edges, growth {rho:.4f}; a cycle of length {len(cyc)}: "
              f"{show(cyc)}", flush=True)
    D = np.full((len(info), len(info)), -1, dtype=np.int64)
    t0 = time.time()
    for j, (c, nodes, ne, rho, cyc) in enumerate(info):
        dist = dijkstra(R, directed=True, indices=nodes, min_only=True)     # dist(v -> C_j)
        cost = np.floor(dist / K)
        for i, (c2, nodes2, *_rest) in enumerate(info):
            if i != j:
                D[i, j] = int(cost[nodes2].min()) if np.isfinite(cost[nodes2]).any() else -1
        # self-walls: leave C_j by an edge that is not one of its critical edges, then return
        inC = np.zeros(n, bool); inC[nodes] = True
        leave = inC[G.src] & ~(crit & (lab[G.src] == c))
        cand = r[leave] + cost[G.dst[leave]]
        cand = cand[np.isfinite(cand)]
        D[j, j] = int(cand.min()) if len(cand) else -1
    print(f"  wall costs D(Ci, Cj) (cell-phases; -1: none), rows from, columns to ({time.time() - t0:.0f}s):",
          flush=True)
    for i in range(len(info)):
        print("   " + " ".join(f"{x:3d}" for x in D[i]), flush=True)
    return D, info


def main():
    mode = sys.argv[1]
    t0 = time.time()
    if mode == 'cyl':
        for w in (int(a) for a in sys.argv[2:]):
            nb = 2 * w
            mask = (1 << nb) - 1
            src, dst = gen_edges(w, 2)
            keep = pc.on_cycles(src, dst)
            src, dst = src[keep], dst[keep]
            pop = np.array([bin(x).count('1') for x in range(1 << nb)], dtype=np.int64)
            wt = pop[src & mask]

            def show(cyc):
                if len(cyc) > 24:
                    return "(long)"
                cols = (src[cyc] & mask).tolist()
                return " / ".join("|".join("".join("#" if (c >> (t * w + j)) & 1 else "." for c in cols)
                                           for j in range(w)) for t in (0, 1))
            print(f"cylinder w={w}: {len(src)} edges on cycles ({time.time() - t0:.0f}s)", flush=True)
            D, info = walls(src, dst, wt, w, show)
            self_ = [D[i, i] for i in range(len(D)) if D[i, i] >= 0]
            pair = [D[i, j] + D[j, i] for i in range(len(D)) for j in range(i + 1, len(D))
                    if D[i, j] >= 0 and D[j, i] >= 0]
            print(f"  cheapest wall per unit length: self {min(self_) / w if self_ else None}, "
                  f"pair (two walls) {min(pair) / (2 * w) if pair else None} ({time.time() - t0:.0f}s)", flush=True)
    else:
        W, ok, adm = pf.allowed_table()
        for arg in sys.argv[2:]:
            a, b = (int(v) for v in arg.split(","))
            src, dst, wt, g, U, V, r = pf.debruijn(a, b, W, ok, adm)

            def show(cyc):
                if len(cyc) > 40:
                    return "(long)"
                return ("".join(str(int((U[k] >> r) & 1)) for k in cyc) + " / "
                        + "".join(str(int((V[k] >> r) & 1)) for k in cyc))
            print(f"family ({a},{b}): {len(src)} edges ({time.time() - t0:.0f}s)", flush=True)
            D, info = walls(src, dst, wt, 1, show)
            L = (a * a + b * b) ** 0.5
            self_ = [D[i, i] for i in range(len(D)) if D[i, i] >= 0]
            pair = [D[i, j] + D[j, i] for i in range(len(D)) for j in range(i + 1, len(D))
                    if D[i, j] >= 0 and D[j, i] >= 0]
            print(f"  cheapest wall per unit length: self {min(self_) / L if self_ else None:.4f}, "
                  f"pair (two walls) {min(pair) / (2 * L) if pair else float('nan'):.4f} "
                  f"({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main()
