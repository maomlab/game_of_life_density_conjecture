"""Charge discrepancy of density-1/2 period-2 configurations at scale (paper/height_functions_period2,
experiment E9; 2026-11-29).

Density-1/2 orbits of vertical period w are the closed walks of the critical graph of p2_critical.py.
The weight of an edge, c = 2 (live cell-phases of the middle column) - 2w = 2 (#S - #D)(column),
is the charge q of that column, and on critical edges c(u -> v) + V(v) = V(u).  So:

  (1) Bands.  The charge of a full-circumference band of columns along a walk is a difference of
      potentials, and its edge boundary has 2w edges.  HB for all bands of all density-1/2 orbits of
      vertical period w  <=>  max V - min V <= 2w within every strongly connected component.

  (2) Random tori.  A random walk of length L in a component, closed by a shortest path back to its
      start, is a density-1/2 period-2 configuration on a w x n torus (n ~ L).  For each sample:
      the Life rule and #S = #D are re-checked; HB on the torus (= a saturated orientation exists,
      max-flow); and the G-norm ||q||_G = min{ max |phi| : div phi = q } = max_Q |q(Q)| / |dQ|
      (paper prop:gnorm), by LP.  ||q||_G <= 1 is HB; = 1 means a tight set.
usage (from search/): python3 hb_discrepancy.py W [SAMPLES [L]]"""
import sys
ARGV = list(sys.argv)
import time
from collections import Counter, deque
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from scipy.sparse.csgraph import connected_components

import p2_critical as PC
from hb_orientation import orient


def life_step(A):
    n = sum(np.roll(np.roll(A, a, 0), b, 1) for a in (-1, 0, 1) for b in (-1, 0, 1)) - A
    return ((n == 3) | ((A == 1) & (n == 2))).astype(np.int64)


def components(crit):
    nodes, s, d, w, p = crit
    n = len(nodes)
    G = sp.csr_matrix((np.ones(len(s)), (s, d)), shape=(n, n))
    _, lab = connected_components(G, directed=True, connection='strong')
    nb = w * p
    pop = np.array([bin(int(v) & ((1 << nb) - 1)).count('1') for v in nodes])
    c = 2 * pop[s] - p * w                       # charge of the middle column of edge s -> d
    succ = {}
    for a, b, cc in zip(s, d, c):
        succ.setdefault(int(a), []).append((int(b), int(cc)))
    comps = {}
    for k in np.unique(lab[s]):
        vs = [int(v) for v in np.unique(s[lab[s] == k])]
        # potentials by BFS: V(d) = V(s) - c
        V = {vs[0]: 0}
        dq = deque([vs[0]])
        while dq:
            u = dq.popleft()
            for v, cc in succ.get(u, []):
                if lab[v] != k:
                    continue
                if v not in V:
                    V[v] = V[u] - cc
                    dq.append(v)
                else:
                    assert V[v] == V[u] - cc, 'not a potential: inconsistent cycle'
        comps[int(k)] = (vs, V)
    return comps, succ, lab


def to_config(crit, walk):
    nodes, s, d, w, p = crit
    nb = w * p
    cols = [int(nodes[v]) & ((1 << nb) - 1) for v in walk]
    A = np.array([[(x >> r) & 1 for x in cols] for r in range(w)], dtype=np.int64)
    B = np.array([[(x >> (w + r)) & 1 for x in cols] for r in range(w)], dtype=np.int64)
    return A, B


def gnorm(A, B):
    """min t s.t. div phi = q, |phi| <= t on the torus (phi on horizontal and vertical edges)."""
    R, C = A.shape
    N = R * C
    S = (A & B).ravel(); Dd = ((1 - A) & (1 - B)).ravel()
    q = 2.0 * (S - Dd)
    idx = np.arange(N).reshape(R, C)
    tail = np.concatenate([idx.ravel(), idx.ravel()])
    head = np.concatenate([np.roll(idx, -1, 1).ravel(), np.roll(idx, -1, 0).ravel()])
    E = 2 * N
    # variables phi_e (E), t; div at x = sum_{tail = x} phi - sum_{head = x} phi
    rows = np.concatenate([tail, head]); cols = np.concatenate([np.arange(E), np.arange(E)])
    vals = np.concatenate([np.ones(E), -np.ones(E)])
    Aeq = sp.csr_matrix((vals, (rows, cols)), shape=(N, E + 1))
    # |phi_e| <= t
    I = sp.identity(E, format='csr')
    tcol = sp.csr_matrix(-np.ones((E, 1)))
    Aub = sp.vstack([sp.hstack([I, tcol]), sp.hstack([-I, tcol])]).tocsr()
    obj = np.zeros(E + 1); obj[-1] = 1
    r = linprog(obj, A_ub=Aub, b_ub=np.zeros(2 * E), A_eq=Aeq, b_eq=q,
                bounds=[(None, None)] * E + [(0, None)], method='highs')
    return r.fun if r.status == 0 else None


def main(w, samples=20, L=2000, seed=1):
    t0 = time.time()
    crit = PC.critical(w)
    nodes, s, d, _, p = crit
    comps, succ, lab = components(crit)
    print(f"w = {w}: {len(comps)} strongly connected components ({time.time() - t0:.0f}s)")
    worst = 0
    for k, (vs, V) in sorted(comps.items(), key=lambda kv: -len(kv[1][0])):
        spread = max(V.values()) - min(V.values())
        worst = max(worst, spread)
        print(f"  component of {len(vs)} states: band charge spread max V - min V = {spread} "
              f"(HB for bands needs <= 2w = {2 * w})")
    print(f"  (1) bands: {'HB holds for every band' if worst <= 2 * w else 'BAND VIOLATOR'} "
          f"(largest spread {worst}, bound {2 * w})")
    rng = np.random.default_rng(seed)
    big = [k for k, (vs, V) in comps.items() if len(vs) > 4]
    stats = Counter(); gn = []
    for i in range(samples):
        k = big[i % len(big)]
        vs, V = comps[k]
        start = vs[rng.integers(len(vs))]
        walk = [start]
        for _ in range(L):
            nxt = [v for v, _c in succ[walk[-1]] if lab[v] == k]
            walk.append(nxt[rng.integers(len(nxt))])
        # close: BFS from walk[-1] back to start inside the component
        prev = {walk[-1]: None}; dq = deque([walk[-1]])
        while start not in prev:
            u = dq.popleft()
            for v, _c in succ[u]:
                if lab[v] == k and v not in prev:
                    prev[v] = u; dq.append(v)
        back = []; u = start
        while u != walk[-1]:
            back.append(u); u = prev[u]
        walk = walk + back[::-1][:-1] if back else walk[:-1]
        # walk is a closed walk (last state -> walk[0]); its columns form the torus
        A, B = to_config(crit, walk)
        ok_life = (life_step(A) == B).all() and (life_step(B) == A).all()
        nS = int((A & B).sum()); nD = int(((1 - A) & (1 - B)).sum())
        feas, _, _ = orient(A, B)
        g = gnorm(A, B)
        stats[(ok_life, nS == nD, feas)] += 1
        gn.append(g)
        print(f"  sample {i}: {w} x {A.shape[1]} torus, component {len(vs)} states, life {ok_life}, "
              f"#S = #D {nS == nD}, HB (orientation) {feas}, ||q||_G = {g:.4f} ({time.time() - t0:.0f}s)",
              flush=True)
    print(f"  (2) random tori: (life ok, balanced, HB) -> count {dict(stats)}; ||q||_G: min {min(gn):.4f}, "
          f"max {max(gn):.4f}")


if __name__ == '__main__':
    main(int(ARGV[1]), int(ARGV[2]) if len(ARGV) > 2 else 20, int(ARGV[3]) if len(ARGV) > 3 else 2000)
