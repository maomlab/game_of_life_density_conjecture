"""Do the rotor-carrying words of a translation family tile freely in the plane? (2026-12-03)

In family (7,4) two components of the critical graph carry rotors on every cycle and have growth
rate 1.0251 (`closure_ground_states.py`): free sequences of two cycles through a common state are
density-1/2 oscillators with rotors, a one-dimensional freedom.  As for vertical period 5
(`entropy_rotor_walls.py`), the question is whether it extends to two dimensions.  For each pair
of cycles through a common state, both are rotated to start there, repeated to a common length L,
and unfolded to the same R x C torus (cell (i, j) = word index b i - a j mod L).  The two R x C
blocks X, Y tile freely iff all 16 arrangements of a 2 x 2 array of blocks obey the period-2 rule
(the rule at a cell sees at most a 2 x 2 array of blocks, since R, C >= 3).  Checked by direct
simulation.
usage (from search/): python3 entropy_family_rotor.py A B [MAXCYC [LMAX]]"""
import itertools
import math
import sys

import networkx as nx
import numpy as np

import closure_ground_states as CG


def main(a, b, maxcyc=200, lmax=2000):
    r = abs(a) + abs(b)
    n = 2 * r
    u, v = CG.load(a, b)
    G = nx.DiGraph()
    G.add_edges_from(zip(u.tolist(), v.tolist()))
    rot = {s: bool(((s & ((1 << n) - 1)) ^ (s >> n)) & 1) for s in G}
    tot = {"pairs": 0, "free": 0}
    for comp in nx.strongly_connected_components(G):
        H = G.subgraph(comp)
        if H.number_of_edges() <= H.number_of_nodes() or not any(rot[s] for s in comp):
            continue
        cycles = list(itertools.islice(nx.simple_cycles(H), maxcyc))
        print(f"family ({a},{b}): rotor component of {len(comp)} states, {len(cycles)} simple cycles "
              f"(lengths {sorted(len(c) for c in cycles)})", flush=True)
        for c1, c2 in itertools.combinations(cycles, 2):
            sh = set(c1) & set(c2)
            if not sh:
                continue
            s0 = min(sh)
            rr = lambda c: c[c.index(s0):] + c[:c.index(s0)]
            L = math.lcm(len(c1), len(c2))
            if L > lmax:
                continue
            X = CG.unfold(rr(c1) * (L // len(c1)), a, b, r)
            Y = CG.unfold(rr(c2) * (L // len(c2)), a, b, r)
            R, C = X[0].shape
            ok = True
            for arr in itertools.product((0, 1), repeat=4):
                A = np.block([[(X, Y)[arr[0]][0], (X, Y)[arr[1]][0]], [(X, Y)[arr[2]][0], (X, Y)[arr[3]][0]]])
                B = np.block([[(X, Y)[arr[0]][1], (X, Y)[arr[1]][1]], [(X, Y)[arr[2]][1], (X, Y)[arr[3]][1]]])
                if not ((CG.step(A) == B).all() and (CG.step(B) == A).all()):
                    ok = False
                    break
            tot["pairs"] += 1
            tot["free"] += ok
            if ok:
                print(f"  FREE PAIR: cycle lengths {len(c1)}, {len(c2)}, torus {R} x {C}", flush=True)
                if "sites" not in tot:
                    tot["sites"] = sites(X, Y, a, b, L)
    print(f"family ({a},{b}): {tot}")


def sites(X, Y, a, b, L):
    """Split the cells where X and Y differ (on their minimal R0 x C0 torus) into sites (8-connected
    groups).  If any two sites are more than 2 apart (Chebyshev, on the torus), every cell's rule
    (its 3 x 3 window in both generations) meets at most one site, so each site can be set to its X
    or its Y filling independently: entropy >= (#sites) log 2 / (R0 C0) per cell, a rigorous bound.
    Returns that bound's denominator R0 C0 / #sites, or None if the sites are too close."""
    R0, C0 = L // math.gcd(abs(b), L), L // math.gcd(abs(a), L)
    d = (X[0][:R0, :C0] != Y[0][:R0, :C0]) | (X[1][:R0, :C0] != Y[1][:R0, :C0])
    cells = [tuple(map(int, c)) for c in zip(*np.nonzero(d))]
    groups = []
    for c in cells:
        near = [g for g in groups if any(max(min(abs(c[0] - e[0]), R0 - abs(c[0] - e[0])),
                                              min(abs(c[1] - e[1]), C0 - abs(c[1] - e[1]))) <= 1 for e in g)]
        merged = [c] + [e for g in near for e in g]
        groups = [g for g in groups if g not in near] + [merged]
    dist = lambda e, f: max(min(abs(e[0] - f[0]), R0 - abs(e[0] - f[0])), min(abs(e[1] - f[1]), C0 - abs(e[1] - f[1])))
    sep = min((dist(e, f) for g, h in itertools.combinations(groups, 2) for e in g for f in h), default=99)
    rows = [''.join('S' if X[0][i, j] and X[1][i, j] else '.' if not X[0][i, j] and not X[1][i, j] else
                    'a' if X[0][i, j] else 'b' for j in range(C0)) for i in range(R0)]
    print(f"  sites where the pair differs: {[sorted(g) for g in groups]} on the {R0} x {C0} torus; "
          f"least distance between sites {sep}", flush=True)
    for line in rows:
        print("    ", line)
    if sep <= 2 or R0 < 3 or C0 < 3:
        return None
    print(f"  independent sites: entropy >= log 2 / {R0 * C0 / len(groups):g} per cell, every configuration "
          f"with {int((X[0][:R0, :C0] != X[1][:R0, :C0]).sum())} or so rotor cells per {R0 * C0}", flush=True)
    return R0 * C0 / len(groups)


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), *(int(x) for x in sys.argv[3:5]))
