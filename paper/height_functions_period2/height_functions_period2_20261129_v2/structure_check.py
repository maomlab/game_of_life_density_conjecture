import random, networkx as nx
from global_check import GADGET
def graph(grid, wrap):
    R, C = len(grid), len(grid[0]); G = nx.Graph()
    for i in range(R):
        for j in range(C):
            for a, b in GADGET[grid[i][j]]:
                G.add_edge((i, j, a), (i, j, b))
            for p in "WNES": G.add_node((i, j, p))
    for i in range(R):
        for j in range(C):
            if wrap or j + 1 < C:
                m = ("h", i, j); G.add_edge(m, (i, j, "E")); G.add_edge(m, (i, (j+1) % C, "W"))
            if wrap or i + 1 < R:
                m = ("v", i, j); G.add_edge(m, (i, j, "S")); G.add_edge(m, ((i+1) % R, j, "N"))
    return G
random.seed(5)
bad = 0
for t in range(200):
    R, C = random.randint(3, 8), random.randint(3, 8)
    cells = [random.choice("SRD") for _ in range(R*C)]
    grid = [cells[i*C:(i+1)*C] for i in range(R)]
    Gbox, Gtor = graph(grid, False), graph(grid, True)
    planar = nx.check_planarity(Gbox)[0]
    bip = nx.is_bipartite(Gtor)
    # colour classes: W,E ports and vertical middles in one class
    col = nx.bipartite.color(Gtor)
    ref = col[(0, 0, "W")]
    black = sum(1 for v, c in col.items() if c == ref); white = len(col) - black
    nS, nD = cells.count("S"), cells.count("D")
    ok = planar and bip and (white - black == nS - nD)
    bad += not ok
print("random grids checked: 200; failures:", bad)
