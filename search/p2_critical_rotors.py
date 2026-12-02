"""Entropy of density-1/2 configurations with rotors at fixed vertical period (paper/height_functions_period2,
q:rough(a); 2026-12-02).

The critical graph (p2_critical) of vertical period w has the density-1/2 cylinder orbits as its bi-infinite
walks.  For each strongly connected component: its growth rate rho (entropy log rho per column, i.e.
log rho / w per cell) and the fraction of rotor cells (alive in exactly one generation) on its columns.  A
component with rho > 1 whose subshift contains rotors at positive density answers the rotor version of
q:rough(a): density-1/2 period-2 configurations with rotors have positive entropy.  Also: the growth rate of
the component after deleting all rotor-free columns (walks that use a rotor column infinitely often still
have positive entropy if the rotor-free part is not the only source of branching).
usage (from search/): python3 p2_critical_rotors.py [W ...]"""
import sys
import time
import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

import p2_critical as PC


def rho(li, lj, n):
    if n == 0 or len(li) == 0:
        return 0.0
    A = np.zeros((n, n)); np.add.at(A, (li, lj), 1)
    return float(max(abs(np.linalg.eigvals(A))))


def scc_growth(vs, s, d):
    """Largest growth rate over the SCCs of the graph induced on vertex set vs."""
    keep = np.isin(s, vs) & np.isin(d, vs)
    s, d = s[keep], d[keep]
    if len(s) == 0:
        return 0.0
    u = np.unique(np.concatenate([s, d])); li = np.searchsorted(u, s); lj = np.searchsorted(u, d)
    G = sp.csr_matrix((np.ones(len(li)), (li, lj)), shape=(len(u), len(u)))
    _, lab = connected_components(G, directed=True, connection='strong')
    best = 0.0
    for k in np.unique(lab):
        m = (lab[li] == k) & (lab[lj] == k)
        if m.any():
            w_ = np.unique(np.concatenate([li[m], lj[m]]))
            best = max(best, rho(np.searchsorted(w_, li[m]), np.searchsorted(w_, lj[m]), len(w_)))
    return best


def main(ws=(4, 5, 6)):
    t0 = time.time()
    for w in ws:
        nodes, s, d, _w, p = PC.critical(w, verbose=True)
        nb = 2 * w
        col = nodes.astype(np.int64) & ((1 << nb) - 1)          # the second column of the pair
        A = (col[:, None] >> np.arange(w)) & 1; B = (col[:, None] >> (w + np.arange(w))) & 1
        nrot = (A != B).sum(1)                                   # rotor cells in the column
        u = np.unique(np.concatenate([s, d])); li = np.searchsorted(u, s); lj = np.searchsorted(u, d)
        G = sp.csr_matrix((np.ones(len(li)), (li, lj)), shape=(len(u), len(u)))
        _, lab = connected_components(G, directed=True, connection='strong')
        for k in np.unique(lab):
            m = (lab[li] == k) & (lab[lj] == k)
            if not m.any():
                continue
            vs = np.unique(np.concatenate([s[m], d[m]]))
            r = rho(np.searchsorted(vs, s[m]), np.searchsorted(vs, d[m]), len(vs))
            rc = nrot[vs]
            if rc.max() == 0 and r < 1 + 1e-9:
                continue
            r_rot = scc_growth(vs[rc > 0], s[m], d[m])          # walks through rotor columns only
            r_free = scc_growth(vs[rc == 0], s[m], d[m])        # walks through rotor-free columns only
            print(f"w = {w}: component of {len(vs)} states, {int(m.sum())} edges, growth {r:.4f}; "
                  f"columns with rotors {int((rc > 0).sum())} (max {rc.max()} rotor cells); "
                  f"growth on rotor columns only {r_rot:.4f}, on rotor-free columns only {r_free:.4f}", flush=True)
        print(f"w = {w} done ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main(tuple(int(a) for a in sys.argv[1:]) or (4, 5, 6))
