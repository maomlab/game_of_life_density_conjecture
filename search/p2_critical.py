"""Critical graphs of the period-2 cylinder problem, and the extremal patterns they generate.

Orbits of time period dividing 2 with vertical period w are walks in the column-pair graph of
strip/strip2.py (a state is a pair of consecutive columns, w rows x 2 phases; an edge adds a
column and checks the rule on the middle one).  With edge weight c = 2*(live cell-phases of the
middle column) - 2w, the maximal cycle mean is 0 for w <= 7 (density exactly 1/2).  For a potential
V with c(u->v) + V(v) <= V(u) on every edge, the critical graph consists of the edges with
equality that lie on cycles of the equality subgraph; its cycles are exactly the orbits of
density 1/2 with vertical period w, and its bi-infinite walks are all of them (max-plus algebra).

usage: python3 p2_critical.py w          prints the critical graph: states, edges, components,
                                         growth rate (spectral radius) of each component
       as a module: critical(w), cyl_patterns(cols, rows, wlist, kmax)"""
import sys
import time
import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
sys.path.insert(0, 'strip')
from strip2 import gen_edges


def critical(w, p=2, verbose=True, cache=True):
    """(nodes, s, d, w, p): the critical graph restricted to its nontrivial SCCs.  Cached in
    logs/p2_critical_w{w}_p{p}.npz (not tracked; w = 7 takes about 2 h)."""
    import os
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs', f'p2_critical_w{w}_p{p}.npz')
    if cache and os.path.exists(path):
        z = np.load(path)
        return z['nodes'], z['s'], z['d'], w, p
    out = _critical(w, p, verbose)
    if cache:
        np.savez_compressed(path, nodes=out[0], s=out[1], d=out[2])
    return out


def _critical(w, p=2, verbose=True):
    t0 = time.time()
    nb = w * p; S = 1 << nb
    src, dst = gen_edges(w, p)
    nodes, inv = np.unique(np.concatenate([src, dst]), return_inverse=True)
    s = inv[:len(src)]; d = inv[len(src):]
    n = len(nodes)
    pop = np.array([bin(c).count('1') for c in range(S)], dtype=np.int64)
    c = 2 * pop[nodes[s] & (S - 1)] - p * w
    # longest-path potentials (no positive cycles for w <= 7): V(u) = max(0, max c + V(v))
    order = np.argsort(s, kind='stable'); s, d, c = s[order], d[order], c[order]
    us, starts = np.unique(s, return_index=True)
    V = np.zeros(n, dtype=np.int64)
    for it in range(10 ** 6):
        Vn = V.copy(); Vn[us] = np.maximum(0, np.maximum.reduceat(c + V[d], starts))
        if np.array_equal(Vn, V):
            break
        if Vn.max() > n * (np.abs(c).max() + 1):
            raise RuntimeError('positive cycle: density > 1/2')
        V = Vn
    tight = c + V[d] == V[s]
    s, d = s[tight], d[tight]
    G = sp.csr_matrix((np.ones(len(s)), (s, d)), shape=(n, n))
    ncomp, lab = connected_components(G, directed=True, connection='strong')
    inside = lab[s] == lab[d]
    s, d = s[inside], d[inside]
    comps = {}
    for k in np.unique(lab[s]):
        m = lab[s] == k
        vs = np.unique(np.concatenate([s[m], d[m]]))
        loc = {v: i for i, v in enumerate(vs)}
        li = np.searchsorted(vs, s[m]); lj = np.searchsorted(vs, d[m])
        if len(vs) <= 2000:
            A = np.zeros((len(vs), len(vs)))
            np.add.at(A, (li, lj), 1)
            rho = max(abs(np.linalg.eigvals(A)))
        else:
            from scipy.sparse.linalg import eigs
            A = sp.csr_matrix((np.ones(len(li)), (li, lj)), shape=(len(vs), len(vs)))
            rho = float(max(abs(eigs(A, k=1, which='LM', return_eigenvectors=False, maxiter=100000))))
        comps[int(k)] = (len(vs), int(m.sum()), rho)
    if verbose:
        big = sorted(comps.values(), key=lambda t: -t[0])
        print(f"w={w}: critical graph {len(np.unique(np.concatenate([s, d])))} states, {len(s)} edges, "
              f"{len(comps)} components; largest (states, edges, growth rate): "
              + ", ".join(f"({a_},{b_},{r:.4f})" for a_, b_, r in big[:6]) + f" ({time.time() - t0:.0f}s)",
              flush=True)
    return nodes, s, d, w, p


def columns_of_walks(crit, k, cap=3_000_000):
    """All column sequences X_0..X_{k-1} along walks of the critical graph (k >= 2)."""
    nodes, s, d, w, p = crit
    nb = w * p
    if k == 2:
        st = np.unique(np.concatenate([s, d]))
        return np.stack([nodes[st] >> nb, nodes[st] & ((1 << nb) - 1)], axis=1)
    succ = {}
    for a_, b_ in zip(s, d):
        succ.setdefault(a_, []).append(b_)
    walks = [[v] for v in np.unique(s)]
    for _ in range(k - 2):
        walks = [wk + [b_] for wk in walks for b_ in succ.get(wk[-1], [])]
        if len(walks) > cap:
            raise RuntimeError(f'too many walks ({len(walks)})')
    out = np.zeros((len(walks), k), dtype=np.int64)
    for i, wk in enumerate(walks):
        out[i, 0] = nodes[wk[0]] >> nb
        for j, v in enumerate(wk):
            out[i, j + 1] = nodes[v] & ((1 << nb) - 1)
    return np.unique(out, axis=0)


def cyl_patterns(cols, rows, wlist, cap=3_000_000):
    """Pair-window patterns (layer, row, column) of all density-1/2 cylinder orbits of vertical
    period w in wlist, in all 8 orientations: the window is laid along the walk either with its
    columns (y-periodic orbits) or with its rows (the same orbits turned by 90 degrees)."""
    out = []
    for w in wlist:
        crit = critical(w)
        p, nb = 2, 2 * w
        for turned, (along, across) in enumerate(((cols, rows), (rows, cols))):
            X = columns_of_walks(crit, max(along, 2), cap)[:, :along]
            for r0 in range(w):
                for t0 in (0, 1):
                    lay = []
                    for t in (t0, 1 - t0):
                        # bit (t*w + row) of column X[:, j]; window cell (row r, col j) in this frame
                        cell = np.stack([(X[:, j] >> (t * w + (r0 + r) % w)) & 1
                                         for r in range(across) for j in range(along)], axis=1)
                        lay.append(cell.reshape(-1, across, along))
                    L0, L1 = lay
                    for fx in (False, True):
                        for fy in (False, True):
                            A0, A1 = L0, L1
                            if fx:
                                A0, A1 = A0[:, :, ::-1], A1[:, :, ::-1]
                            if fy:
                                A0, A1 = A0[:, ::-1, :], A1[:, ::-1, :]
                            # (a shape test would never turn square windows: transposes lost)
                            if not turned:                             # rows = across, cols = along
                                B0, B1 = A0, A1
                            else:                                      # transpose into rows x cols
                                B0, B1 = A0.transpose(0, 2, 1), A1.transpose(0, 2, 1)
                            out.append(np.concatenate([B0.reshape(len(B0), -1),
                                                       B1.reshape(len(B1), -1)], axis=1).astype(np.uint8))
            out = [np.unique(np.concatenate(out), axis=0)]
    return np.unique(np.concatenate(out), axis=0)


if __name__ == '__main__':
    critical(int(sys.argv[1]))
