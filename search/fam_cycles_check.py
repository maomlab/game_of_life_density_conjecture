"""Independent check of the density-1/2 cycles that fam_tight finds in a translation family.

fam_tight ... CYCLES writes the tight edges inside cyclic components (uint64 state pairs).  Here
every elementary cycle of that graph (up to MAXC per component) is turned back into a periodic
configuration: the 1D words x, y of period L, with site (i, j) at index b i - a j (mod L), are a
torus pattern for the lattice spanned by (a, b) and the vector that index L stands for.  Checked
directly: Life(x) = y and Life(y) = x at every site, density exactly 1/2, and every 3x3 pair window
(x, y) and (y, x) is admissible; then its windows outside the allowed set are listed, with their
symmetry classes (canon_table), and the new classes are written to OUT (json).
usage: python3 fam_cycles_check.py A B CYCLES OUT [MAXC]   (EXTRA_ALLOWED as in tables())"""
import json
import sys
from collections import defaultdict
import networkx as nx
import numpy as np
from p2_family_core import PAIR, tables
from p2_glue_vocab import canon_table

OFF8 = [(di, dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]


def life(c, n):
    return int(n == 3 or (c and n == 2))


def main():
    a, b, cyc, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    maxc = int(sys.argv[5]) if len(sys.argv) > 5 else 200
    r = abs(a) + abs(b)
    NB = 2 * r
    W, ok, adm = tables()
    canon = canon_table()
    pr = np.fromfile(cyc, dtype=np.uint64).reshape(-1, 2)
    G = nx.DiGraph()
    G.add_edges_from((int(u), int(v)) for u, v in pr)
    comps = [c for c in nx.strongly_connected_components(G) if len(c) > 1 or G.has_edge(next(iter(c)), next(iter(c)))]
    print(f"family ({a},{b}): {G.number_of_nodes()} states, {G.number_of_edges()} edges, "
          f"{len(comps)} cyclic components", flush=True)
    newcl = defaultdict(int)
    rows = []
    for ci, comp in enumerate(sorted(comps, key=lambda c: min(c))):
        H = G.subgraph(comp)
        ncyc = 0
        for cyc_nodes in nx.simple_cycles(H):
            ncyc += 1
            if ncyc > maxc:
                break
            L = len(cyc_nodes)
            mask = (1 << NB) - 1
            x = [int(s) & 1 for s in cyc_nodes]                   # bit 0 of U: cell at index k
            y = [(int(s) >> NB) & 1 for s in cyc_nodes]
            # consecutive states overlap: bit m of state k is the cell at index k + m
            for k, s in enumerate(cyc_nodes):
                s = int(s)
                for m in range(NB):
                    assert (s >> m) & 1 == x[(k + m) % L] and (s >> (NB + m)) & 1 == y[(k + m) % L]
            nb = lambda w, n: sum(w[(n + b * di - a * dj) % L] for di, dj in OFF8)
            assert all(life(x[n], nb(x, n)) == y[n] and life(y[n], nb(y, n)) == x[n] for n in range(L))
            assert 2 * (sum(x) + sum(y)) == 2 * L, "density is not 1/2"
            codes = []
            for n in range(L):
                ca = cb = 0
                for k, (i, j, t) in enumerate(PAIR):
                    m = (n + b * i - a * j) % L
                    ca |= (x[m] if t == 0 else y[m]) << k
                    cb |= (y[m] if t == 0 else x[m]) << k
                codes += [ca, cb]
            codes = np.array(codes)
            assert adm[codes].all()
            bad = codes[~ok[codes]]
            cls = sorted(set(canon[bad].tolist()))
            for c in cls:
                newcl[c] += 1
            rows.append((ci, L, sum(x), x == y, len(bad), len(set(bad.tolist())), cls))
        print(f"  component {ci}: {len(comp)} states, {min(ncyc, maxc)} cycles checked"
              f"{' (truncated)' if ncyc > maxc else ''}", flush=True)
    for ci, L, lx, still, nb_, nu, cls in rows:
        print(f"  comp {ci}: period {L}, live {lx}+{lx}{' still life' if still else ''}, "
              f"{nb_} of {2 * L} windows not allowed ({nu} codes), classes {[hex(c) for c in cls]}")
    allbad = sorted(newcl)
    print(f"verified {len(rows)} cycles: Life period 2 (or 1), density exactly 1/2, all windows "
          f"admissible; {len(allbad)} classes outside the allowed set: {[hex(c) for c in allbad]}")
    json.dump(allbad, open(out, 'w'))


if __name__ == '__main__':
    main()
