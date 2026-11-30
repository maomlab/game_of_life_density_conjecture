"""Search for planar perfect-matching gadgets realizing the saturated HB constraints.

Bits: b_e = 1 iff grid edge e is reversed relative to the reference orientation
(horizontal edges point east, vertical edges point south).  Ports in clockwise
order W, N, E, S.  Saturated in-degree c gives b_E + b_S - b_W - b_N = c - 2.

A gadget is a graph containing the four ports; a port is "external" if it is
matched by the connector.  The gadget accepts ext-set X iff gadget - X has a
perfect matching.  A flip set F means ext = b XOR [port in F].
"""
import itertools, networkx as nx

W, N, E, S = 0, 1, 2, 3
PORTS = [W, N, E, S]
NAMES = "WNES"


def b_support(kind):
    need = {"R": 0, "S": -1, "D": 1}[kind]
    out = set()
    for bits in itertools.product([0, 1], repeat=4):
        if bits[E] + bits[S] - bits[W] - bits[N] == need:
            out.add(frozenset(p for p in PORTS if bits[p]))
    return out


def flip(sets, F):
    return {frozenset(s ^ F) for s in sets}


def count_pm(G):
    """Number of perfect matchings (small graphs, brute force recursion)."""
    nodes = sorted(G.nodes())
    if len(nodes) % 2:
        return 0

    def rec(rem):
        if not rem:
            return 1
        v = min(rem)
        tot = 0
        for u in G.neighbors(v):
            if u in rem and u != v:
                tot += rec(rem - {u, v})
        return tot

    return rec(frozenset(nodes))


def support(G):
    sup = {}
    for r in range(5):
        for X in itertools.combinations(PORTS, r):
            H = G.copy()
            H.remove_nodes_from(X)
            c = count_pm(H)
            if c:
                sup[frozenset(X)] = c
    return sup


def planar_in_order(G):
    H = G.copy()
    fr = ["a%d" % i for i in range(4)]
    for i in range(4):
        H.add_edge(fr[i], PORTS[i])
        H.add_edge(fr[i], fr[(i + 1) % 4])
    return nx.check_planarity(H)[0]


def gadgets(max_internal=2):
    for k in range(max_internal + 1):
        nodes = PORTS + [10 + i for i in range(k)]
        pairs = list(itertools.combinations(nodes, 2))
        for mask in range(1 << len(pairs)):
            G = nx.Graph()
            G.add_nodes_from(nodes)
            G.add_edges_from(p for i, p in enumerate(pairs) if mask >> i & 1)
            # internal nodes must have degree >= 2 to matter
            if any(G.degree(10 + i) < 1 for i in range(k)):
                continue
            yield G


if __name__ == "__main__":
    targets = {kind: b_support(kind) for kind in "RSD"}
    for kind, sup in targets.items():
        print(kind, sorted("".join(NAMES[p] for p in sorted(s)) or "-" for s in sup))
    # catalogue gadget supports (planar, ports in order)
    catalogue = {}
    for G in gadgets(2):
        if not planar_in_order(G):
            continue
        sup = support(G)
        key = frozenset(sup)
        if key not in catalogue or G.number_of_edges() < catalogue[key][0].number_of_edges():
            catalogue[key] = (G, sup)
    print("distinct planar supports:", len(catalogue))
    found = []
    for r in range(5):
        for F in itertools.combinations(PORTS, r):
            F = frozenset(F)
            ok = {}
            for kind in "RSD":
                want = frozenset(flip(targets[kind], F))
                if want in catalogue:
                    ok[kind] = catalogue[want]
            if len(ok) == 3:
                found.append((F, ok))
                print("flip set", "".join(NAMES[p] for p in sorted(F)) or "-")
                for kind in "RSD":
                    G, sup = ok[kind]
                    print("  ", kind, "edges", sorted(G.edges()),
                          "weights", {"".join(NAMES[p] for p in sorted(s)) or "-": c for s, c in sup.items()})
    print("solutions:", len(found))
