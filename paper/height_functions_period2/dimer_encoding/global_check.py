"""Check: perfect matchings of the gadget graph Gamma(sigma) <-> saturated HB orientations.

Torus R x C, charges: 'S' (in-degree 1), 'R' (in-degree 2), 'D' (in-degree 3).
Bits b_e = 1 iff edge reversed relative to the reference (east / south).
Flip set F = {W, S}: ext(port) = b XOR [port in F].
Gadgets (ports W, N, E, S; internal node u):
  rotor : 4-cycle W-N-E-S-W
  stator: W-N, W-S, W-u, E-u
  dead  : W-N, N-E, N-u, S-u
Connectors: one middle node per grid edge (a NOT gate), joining E of the left cell to W of the
right cell, and S of the upper cell to N of the lower cell.
Weighted count: sum over orientations of the product over cells of the number of internal
matchings of the gadget for that external set.
"""
import itertools, random, sys
from functools import lru_cache

GADGET = {
    "R": [("W", "N"), ("N", "E"), ("E", "S"), ("S", "W")],
    "S": [("W", "N"), ("W", "S"), ("W", "u"), ("E", "u")],
    "D": [("W", "N"), ("N", "E"), ("N", "u"), ("S", "u")],
}
CAP = {"S": 1, "R": 2, "D": 3}
FLIP = {"W", "S"}


def build(grid):
    R, C = len(grid), len(grid[0])
    idx = {}

    def node(name):
        if name not in idx:
            idx[name] = len(idx)
        return idx[name]

    edges = []
    for i in range(R):
        for j in range(C):
            t = grid[i][j]
            for a, b in GADGET[t]:
                edges.append((node((i, j, a)), node((i, j, b))))
            for p in "WNES":
                node((i, j, p))
    for i in range(R):
        for j in range(C):
            m = node(("h", i, j))  # between (i,j).E and (i,j+1).W
            edges.append((m, node((i, j, "E"))))
            edges.append((m, node((i, (j + 1) % C, "W"))))
            m = node(("v", i, j))  # between (i,j).S and (i+1,j).N
            edges.append((m, node((i, j, "S"))))
            edges.append((m, node(((i + 1) % R, j, "N"))))
    n = len(idx)
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return n, adj


def count_pm(n, adj):
    full = (1 << n) - 1

    @lru_cache(maxsize=None)
    def rec(rem):
        if rem == 0:
            return 1
        # pivot: remaining vertex with fewest remaining neighbours
        best, bdeg, r = -1, 99, rem
        while r:
            v = (r & -r).bit_length() - 1
            r &= r - 1
            d = bin(adj[v] & rem).count("1")
            if d < bdeg:
                best, bdeg = v, d
                if d <= 1:
                    break
        if bdeg == 0:
            return 0
        v = best
        tot = 0
        nb = adj[v] & rem
        while nb:
            u = (nb & -nb).bit_length() - 1
            nb &= nb - 1
            tot += rec(rem & ~(1 << u) & ~(1 << v))
        return tot

    return rec(full)


def gadget_weight(t, ext):
    """internal matchings of gadget t with external port set ext"""
    nodes = set("WNES") | ({"u"} if t != "R" else set())
    rest = nodes - set(ext)
    E = [e for e in GADGET[t] if e[0] in rest and e[1] in rest]

    def rec(rem):
        if not rem:
            return 1
        v = min(rem)
        return sum(rec(rem - {v, w}) for a, b in E for (x, w) in ((a, b), (b, a))
                   if x == v and w in rem)

    return rec(frozenset(rest))


def orient_count(grid):
    R, C = len(grid), len(grid[0])
    H = [(i, j) for i in range(R) for j in range(C)]
    nE = 2 * R * C
    total = 0
    plain = 0
    for bits in itertools.product([0, 1], repeat=nE):
        bh = {H[k]: bits[k] for k in range(R * C)}
        bv = {H[k]: bits[R * C + k] for k in range(R * C)}
        ok, w = True, 1
        for (i, j) in H:
            bW, bE = bh[(i, (j - 1) % C)], bh[(i, j)]
            bN, bS = bv[((i - 1) % R, j)], bv[(i, j)]
            indeg = 2 - bW - bN + bE + bS
            t = grid[i][j]
            if indeg != CAP[t]:
                ok = False
                break
            b = {"W": bW, "N": bN, "E": bE, "S": bS}
            ext = [p for p in "WNES" if b[p] ^ (p in FLIP)]
            w *= gadget_weight(t, ext)
        if ok:
            plain += 1
            total += w
    return plain, total


if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    shapes = [(3, 3), (3, 4)]
    mismatches = 0
    stats = {"feasible": 0, "infeasible": 0}
    for t in range(trials):
        R, C = random.choice(shapes)
        k = random.randint(0, (R * C) // 3)
        cells = ["S"] * k + ["D"] * k + ["R"] * (R * C - 2 * k)
        random.shuffle(cells)
        grid = [cells[i * C:(i + 1) * C] for i in range(R)]
        n, adj = build(grid)
        pm = count_pm(n, adj)
        plain, weighted = orient_count(grid)
        stats["feasible" if plain else "infeasible"] += 1
        flag = "OK " if pm == weighted else "BAD"
        if pm != weighted:
            mismatches += 1
        print(flag, f"{R}x{C}", "".join("".join(r) for r in grid),
              f"orientations={plain} weighted={weighted} perfect_matchings={pm}")
    print("mismatches:", mismatches, stats)
