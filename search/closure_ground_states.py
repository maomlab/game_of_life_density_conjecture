"""Density-1/2 configurations harvested from the cluster closure runs (2026-12-03).

`fam_tight` (unit kind family-closure) stores the tight edges inside the cyclic components of a
family's critical graph (`results/closure-fam-A-B/cycles_A_B.bin`, uint64 state pairs).  Its
bi-infinite walks are exactly the density-1/2 configurations invariant under (a, b), and its
cycles are the periodic ones.  A state holds 2r cells of each phase word (r = |a| + |b|; bits
0..2r-1 phase 0, 2r..4r-1 phase 1); cell (i, j) of the plane has word index b i - a j.

For each family this reports:
  * per strongly connected component: size, growth rate, whether rotors occur on its walks, and
    the growth rate of the walks that use only rotor-carrying states (entropy carried by rotors
    along this direction, cf. q:rough(a));
  * for up to NCYC cycles per component: the cycle unfolded to a rectangular torus, checked by
    direct simulation (Life in both directions, density exactly 1/2), and its HB tight sets
    (hb_tight_sets.analyse): whether any proper tight set of positive excess contains a rotor
    (S6, and the 7x7 box result of 2026-12-03, on new ground states).

usage (from search/): python3 closure_ground_states.py A B [NCYC [MAXLEN]]"""
import math
import sys
from collections import Counter
from pathlib import Path

import networkx as nx
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

import hb_tight_sets as T

ROOT = Path(__file__).resolve().parents[1]


def load(a, b):
    f = next(ROOT.glob(f"results/*/cycles_{a}_{b}.bin"))
    e = np.fromfile(f, dtype=np.uint64).reshape(-1, 2)
    return e[:, 0], e[:, 1]


def shift_ok(u, v, r):
    """Whether v = u shifted by one cell (u's cell 1.. = v's cell 0..) in both phases."""
    n = 2 * r
    m = (1 << (n - 1)) - 1
    for ph in (0, 1):
        uu, vv = (int(u) >> (n * ph)) & ((1 << n) - 1), (int(v) >> (n * ph)) & ((1 << n) - 1)
        if (uu >> 1) & m != vv & m:
            return False
    return True


def growth(H):
    n = H.number_of_nodes()
    if H.number_of_edges() <= n:
        return 1.0 if H.number_of_edges() == n else 0.0
    idx = {v: i for i, v in enumerate(H)}
    M = sp.csr_matrix((np.ones(H.number_of_edges()), ([idx[u] for u, _ in H.edges()], [idx[v] for _, v in H.edges()])),
                      shape=(n, n))
    if n < 400:
        return float(max(abs(np.linalg.eigvals(M.toarray()))))
    # H is strongly connected, so M + I is primitive: power iteration converges, and the
    # Collatz-Wielandt bounds min / max (Mv)_i / v_i bracket the spectral radius (ARPACK's eigs
    # gave different answers on the same 440-state graph)
    v = np.ones(n)
    lo, hi = 0.0, np.inf
    for it in range(200000):
        w = M @ v
        q = w / v
        lo, hi = q.min(), q.max()
        if hi - lo < 1e-7:
            break
        v = (w + v) / np.linalg.norm(w + v)
    return float((lo + hi) / 2)


def unfold(cyc, a, b, r):
    """The torus configuration of a cycle of states (word x[t] = cell 0 of state t)."""
    L = len(cyc)
    n = 2 * r
    x0 = np.array([int(s) & 1 for s in cyc], dtype=np.uint8)
    x1 = np.array([(int(s) >> n) & 1 for s in cyc], dtype=np.uint8)
    R, C = L // math.gcd(abs(b), L), L // math.gcd(abs(a), L)
    i, j = np.meshgrid(np.arange(R), np.arange(C), indexing='ij')
    m = (b * i - a * j) % L
    A, B = x0[m], x1[m]
    reps = (-(-6 // R), -(-6 // C))           # at least 6 x 6, so that no cell is its own neighbour
    return np.tile(A, reps), np.tile(B, reps)


def step(A):
    n = sum(np.roll(np.roll(A, di, 0), dj, 1) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj)
    return ((n == 3) | ((A == 1) & (n == 2))).astype(np.uint8)


def components(Qg):
    """The 4-connected components of a set on the torus, each with a flag: does its lift to the
    plane wrap (an infinite set), or is it finite?  Excess and cut are additive over components,
    so every component of a tight set is tight (HB holds on these tori)."""
    R, C = Qg.shape
    lift = {}
    out = []
    for start in zip(*np.nonzero(Qg)):
        start = (int(start[0]), int(start[1]))
        if start in lift:
            continue
        lift[start] = start
        stack, cells, wraps = [start], [start], False
        while stack:
            (i, j) = stack.pop()
            li, lj = lift[(i, j)]
            for di, dj in ((0, 1), (1, 0), (0, -1), (-1, 0)):
                ni, nj = (i + di) % R, (j + dj) % C
                if not Qg[ni, nj]:
                    continue
                L2 = (li + di, lj + dj)
                if (ni, nj) in lift:
                    if lift[(ni, nj)] != L2:
                        wraps = True
                else:
                    lift[(ni, nj)] = L2
                    stack.append((ni, nj))
                    cells.append((ni, nj))
        m = np.zeros_like(Qg)
        for c in cells:
            m[c] = True
        out.append((m, wraps))
    return out


def main(a, b, ncyc=40, maxlen=200):
    r = abs(a) + abs(b)
    u, v = load(a, b)
    assert all(shift_ok(u[k], v[k], r) for k in range(min(len(u), 2000))), "unexpected state shift"
    G = nx.DiGraph()
    G.add_edges_from(zip(u.tolist(), v.tolist()))
    n = 2 * r
    rot = {s: bool(((s & ((1 << n) - 1)) ^ (s >> n)) & 1) for s in G}     # cell 0 is a rotor
    print(f"family ({a},{b}): {G.number_of_nodes()} states, {G.number_of_edges()} tight edges", flush=True)
    stats = Counter()
    shapes = Counter()
    for comp in sorted(nx.strongly_connected_components(G), key=len, reverse=True):
        H = G.subgraph(comp)
        if H.number_of_edges() == 0:
            continue
        gr = growth(H)
        nrot = sum(rot[s] for s in comp)
        Hr = H.subgraph([s for s in comp if rot[s]])
        grr = max([growth(Hr.subgraph(c)) for c in nx.strongly_connected_components(Hr)] or [0.0])
        Hf = H.subgraph([s for s in comp if not rot[s]])
        grf = max([growth(Hf.subgraph(c)) for c in nx.strongly_connected_components(Hf)] or [0.0])
        # walks through rotor states at positive frequency but free elsewhere: growth of the
        # component is the relevant number; report both
        print(f"  component {len(comp)} states, {H.number_of_edges()} edges, growth {gr:.4f}; "
              f"rotor states {nrot}; growth on rotor states only {grr:.4f}, without rotor states {grf:.4f}", flush=True)
        seen = 0
        for cyc in nx.simple_cycles(H, length_bound=maxlen):
            if seen >= ncyc:
                break
            seen += 1
            A, B = unfold(cyc, a, b, r)
            ok = (step(A) == B).all() and (step(B) == A).all()
            S, D = int((A & B).sum()), int(((1 - A) & (1 - B)).sum())
            stats['cycles'] += 1
            stats['life ok'] += ok
            stats['density 1/2'] += (S == D)
            stats['with rotors'] += bool((A != B).any())
            if not ok or S != D or A.size > 40000:
                continue
            res = T.analyse(A, B)
            if res is None:
                stats['no perfect flow'] += 1
                continue
            k, sets, best = res
            if best is not None:
                stats['with a proper tight set'] += 1
                # does any minimal tight set (closure of one residual component) contain a rotor?
                ex = T.residual_components(A, B)
                kk, lab, Rg, Sv, Dv = ex
                found = set()
                for comp_i in range(kk):
                    Q = T.closure(Rg, np.flatnonzero(lab == comp_i), A.size)
                    if not (0 < Q.sum() < A.size):
                        continue
                    for m, wraps in components(Q.reshape(A.shape)):
                        if not (A[m] != B[m]).any():
                            continue
                        kind = 'wrapping' if wraps else 'FINITE'
                        if kind in found:
                            continue
                        found.add(kind)
                        stats[f'{kind} tight set with a rotor'] += 1
                        if not wraps or stats[f'{kind} tight set with a rotor'] <= 2:
                            print(f"    {kind} tight set with a rotor ({int(m.sum())} cells), cycle length {len(cyc)}",
                                  flush=True)
                            for line in T.picture(A, B, m)[:12]:
                                print("     ", line)
                size, exv, cut, Qg = best
                rows, cols = np.nonzero(Qg)
                shapes[(size, exv, cut, int(np.ptp(rows)) + 1, int(np.ptp(cols)) + 1)] += 1
    print(f"family ({a},{b}): {dict(stats)}")
    for key, c in shapes.most_common(8):
        print(f"  smallest tight set: {key[0]} cells, excess {key[1]}, boundary {key[2]}, box {key[3]}x{key[4]}: {c}")


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    main(a, b, *(int(x) for x in sys.argv[3:5]))
