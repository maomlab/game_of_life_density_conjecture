"""Point flux polygons among density-1/2 configurations of vertical period w (paper/height_functions_period2,
q:point; 2026-12-02).

A configuration of vertical period w and density 1/2 is a closed walk in the critical graph (p2_critical).  A
horizontal band of h rows (rows r0 .. r0+h-1 mod w) wraps around the torus w x L, has 2L boundary edges, and is
tight iff its charge #S - #D equals L: iff the walk has mean weight exactly 1, where the weight of a column is
its charge in the band.  HB bounds the mean by 1, so this is a max-cycle-mean question: is mean 1 attained
(Bellman-Ford threshold test as in strip_lambda.exceeds)?  If it is, closed walks in the tight subgraph give
configurations with Fv frozen; all simple cycles (or random closed walks, if there are too many) are checked by the flux LPs (hb_flux) for Fh frozen as well (a point).
usage (from search/): python3 hb_flux_point_vper.py [W ...]"""
import sys
import time
from collections import Counter
import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

import p2_critical as PC
import hb_discrepancy as HD
import hb_flux as HF


def tight_subgraph(s, d, wt):
    """Edges on cycles of mean exactly 1 (weights wt - 1, longest-path potentials floored at 0);
    None if there is a cycle of mean > 1."""
    n = int(max(s.max(), d.max())) + 1
    c = wt - 1
    order = np.argsort(s, kind='stable'); s, d, c = s[order], d[order], c[order]
    us, starts = np.unique(s, return_index=True)
    V = np.zeros(n, dtype=np.int64)
    for _ in range(10 ** 6):
        Vn = V.copy(); Vn[us] = np.maximum(0, np.maximum.reduceat(c + V[d], starts))
        if np.array_equal(Vn, V):
            break
        if Vn.max() > n * (np.abs(c).max() + 1):
            return None
        V = Vn
    t = c + V[d] == V[s]
    G = sp.csr_matrix((np.ones(int(t.sum())), (s[t], d[t])), shape=(n, n))
    _, lab = connected_components(G, directed=True, connection='strong')
    t &= lab[s] == lab[d]
    return s[t], d[t]


def closed_walk(s, d, rng, L=40):
    succ = {}
    for a, b in zip(s, d):
        succ.setdefault(int(a), []).append(int(b))
    v = int(s[rng.integers(len(s))])
    walk, seen = [v], {v: 0}
    for _ in range(10 * L):
        v = succ[v][rng.integers(len(succ[v]))]
        if v in seen and len(walk) - seen[v] >= min(L, 4):
            return walk[seen[v]:]
        seen[v] = len(walk); walk.append(v)
    return None


def main(ws=(4, 5, 6), samples=30, seed=5):
    rng = np.random.default_rng(seed)
    t0 = time.time()
    for w in ws:
        crit = PC.critical(w, verbose=False)
        nodes, s, d, _w, p = crit
        col = nodes.astype(np.int64) & ((1 << (2 * w)) - 1)
        A = np.array([(col >> r) & 1 for r in range(w)]); B = np.array([(col >> (w + r)) & 1 for r in range(w)])
        ch = (A & B) - ((1 - A) & (1 - B))          # w x nodes: charge per row
        for h in range(1, w):
            for r0 in range(w):
                rows = [(r0 + k) % w for k in range(h)]
                wt = ch[rows].sum(0)[s]
                ts = tight_subgraph(s, d, wt)
                if ts is None:
                    print(f"w = {w}, rows {rows}: a cycle of mean > 1 (HB violated?!)", flush=True)
                    continue
                if len(ts[0]) == 0:
                    continue
                st = Counter()
                import networkx as nx
                G = nx.DiGraph(); G.add_edges_from(zip(ts[0].tolist(), ts[1].tolist()))
                cycles = []
                for cyc in nx.simple_cycles(G):
                    cycles.append(cyc)
                    if len(cycles) >= 2000:
                        break
                walks = cycles if len(cycles) < 2000 else [closed_walk(ts[0], ts[1], rng) for _ in range(samples)]
                for walk in walks:
                    if walk is None:
                        continue
                    Ac, Bc = HD.to_config(crit, walk)
                    if Ac.shape[1] < 3:
                        Ac, Bc = np.tile(Ac, (1, -(-3 // Ac.shape[1]))), np.tile(Bc, (1, -(-3 // Bc.shape[1])))
                    M, rhs, fv, fh, R, C, head, tail = HF.model(Ac, Bc)
                    rv = HF.lp_range(M, rhs, fv); rh = HF.lp_range(M, rhs, fh)
                    if rv is None or rh is None:
                        st['infeasible'] += 1
                        continue
                    dv, dh = rv[1] - rv[0] < 1e-7, rh[1] - rh[0] < 1e-7
                    st[{(True, True): 'POINT', (True, False): 'Fv frozen', (False, True): 'Fh frozen',
                        (False, False): '2-dimensional'}[(dv, dh)]] += 1
                    if dv and dh:
                        np.savez_compressed(f"logs/flux_point_vper_w{w}.npz", A=Ac.astype(np.uint8), B=Bc.astype(np.uint8))
                print(f"w = {w}, band rows {rows}: mean 1 attained ({len(ts[0])} tight edges, "
                      f"{len(cycles)}{'+' if len(cycles) >= 2000 else ''} simple cycles); "
                      f"closed walks: {dict(st)} ({time.time() - t0:.0f}s)", flush=True)
        print(f"w = {w} done ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main(tuple(int(a) for a in sys.argv[1:]) or (4, 5, 6))
