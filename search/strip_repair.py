"""Roadmap S.1 (2026-12-09): repair the carried-over letter potentials of a union locally instead of
solving the whole eta = 0 LP.

Step 1 (MEASURE=1, the default): how far from feasible is the carried-over phi?  The product graph
with integer weights w(e) = D chi(e) - phi(k', bot) + phi(k, top) (exact_slack's convention: an
eta = 0 certificate exists for phi iff no cycle has positive weight) is relaxed by vectorized
Bellman-Ford (longest paths from a virtual source); every cycle of the predecessor graph is a
positive cycle.  Reports the positive cycles found per pass and the skeleton states and letter
potentials they touch, against the free set F (states without a unique old partner).

Step 2 (working-set repair): the LP on a working set E' of edges (vertex potentials on its vertices,
phi free on F and fixed elsewhere), started from the positive cycles, centre-solved (zero objective,
IPM without crossover), checked globally by exact cycle mean; positive cycles found by the
Bellman-Ford pass are added to E' until none remains; then exact rounding on the tight edges of the
working-set centre (strip_g3_exact).
usage: BASE_CLASSES=.. BASE_CERT=.. python3 search/strip_repair.py OUT.npz CLASS_HEX[+..] [MEASURE|REPAIR]"""
import collections
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
sys.path.insert(0, os.path.dirname(__file__))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')
t0 = time.time()


def say(*a):
    print(*a, f'({time.time() - t0:.0f}s)', flush=True)


def skel(classes, adm):
    W = np.intersect1d(pairwin.class_members(classes), adm)
    sk = S.product_skeleton(S.extension_skeleton(W, 4, 'up'), S.extension_skeleton(W, 4, 'down'))
    return W, sk, S.skeleton_table(sk)


def carry_over(base, group):
    """The carried-over phi (as in strip_group_cert.py): phi1 (K, 16) int64 on the 1/D grid, the mask
    of states with exactly one live old partner, and the window set / skeleton / product."""
    adm = np.flatnonzero(pairwin.admissible_table())
    z = np.load(os.environ.get('BASE_CERT', os.path.join(ROOT, 'results/local/S69_depth4_exact_certificate.npz')))
    phiD, D = z['phiD'], int(z['D'])
    _, _, T0 = skel(base, adm)
    W, sk, T = skel(base + group, adm)
    K = sk.K
    rel = collections.defaultdict(set)
    seen, stack = {(0, 0)}, [(0, 0)]
    while stack:
        a, b = stack.pop()
        rel[a].add(b)
        for g in range(16):
            na = int(T[a, g])
            if na < 0:
                continue
            nb = int(T0[b, g]) if b >= 0 else -1
            if (na, nb) not in seen:
                seen.add((na, nb))
                stack.append((na, nb))
    phi1 = np.zeros((K, 16), dtype=np.int64)
    fixed = np.zeros(K, dtype=bool)
    nlive = np.zeros(K, dtype=np.int64)
    for a, bs in rel.items():
        live = sorted(b for b in bs if b >= 0)
        if live:
            phi1[a] = phiD[live[0]]
        fixed[a] = len(live) == 1
        nlive[a] = len(live)
    return W, sk, phi1, D, fixed, nlive


def weights(PA, phi, D):
    """Step edges (the ones with a letter potential) and their integer weights at eta = 0."""
    TOP, BOT = S._topbot()
    st = np.flatnonzero(PA.kind == 0)
    c, k, kk, chi = PA.c[st], PA.k[st], PA.kk[st], PA.chi[st]
    w = np.where(chi != 127, chi.astype(np.int64) * D, 0) - phi[kk, BOT[c]] + phi[k, TOP[c]]
    return st, PA.src[st].astype(np.int64), PA.dst[st].astype(np.int64), w


def positive_cycles(n, s, t, w, passes=200, want=10 ** 9):
    """Vectorized Bellman-Ford (longest paths from a virtual source at 0 on every vertex).  After each
    pass the predecessor graph (a functional graph on the vertices) is searched for cycles; each one
    is a positive cycle of the weights.  Returns the list of cycles (arrays of edge indices) and the
    number of passes; stops early when the relaxation converges (no positive cycle) or `want` cycles
    are found."""
    dist = np.zeros(n, dtype=np.int64)
    pred = np.full(n, -1, dtype=np.int64)
    order = np.argsort(t, kind='stable')
    ts = t[order]
    starts = np.flatnonzero(np.r_[True, ts[1:] != ts[:-1]])
    found, seen_cyc = [], set()
    for p in range(passes):
        cand = dist[s] + w
        cs = cand[order]
        best = np.maximum.reduceat(cs, starts)
        tv = ts[starts]
        imp = best > dist[tv]
        if not imp.any():
            return found, p, True
        # the edge attaining the maximum for each improved target
        rep = np.repeat(best, np.diff(np.r_[starts, len(ts)]))
        hit = order[cs == rep]
        hit = hit[imp[np.searchsorted(tv, t[hit])]]
        # keep one edge per target (the first)
        _, first = np.unique(t[hit], return_index=True)
        hit = hit[first]
        dist[t[hit]] = cand[hit]
        pred[t[hit]] = hit
        if p % 5 != 4 and p != passes - 1:
            continue
        # cycles of the predecessor graph: follow pred from every vertex with a predecessor
        par = np.where(pred >= 0, s[np.maximum(pred, 0)], -1)
        state = np.zeros(n, dtype=np.int8)          # 0 new, 1 on the current walk, 2 done
        for v0 in np.flatnonzero(par >= 0):
            if state[v0]:
                continue
            walk, v = [], v0
            while v >= 0 and state[v] == 0:
                state[v] = 1
                walk.append(v)
                v = par[v]
            if v >= 0 and state[v] == 1:            # a cycle through v
                i = walk.index(v)
                cyc = tuple(sorted(int(pred[u]) for u in walk[i:]))
                if cyc not in seen_cyc:
                    seen_cyc.add(cyc)
                    found.append(np.array(cyc))
            for u in walk:
                state[u] = 2
        if len(found) >= want:
            return found, p + 1, False
    return found, passes, False


def main(out, group_hex, mode='MEASURE'):
    base = [int(r) for r in json.load(open(os.environ.get('BASE_CLASSES', os.path.join(ROOT, 'hpc/units/data/support_A2D_3x10.json'))))]
    group = [g for g in (int(x, 16) for x in group_hex.split('+')) if g not in base]
    W, sk, phi1, D, fixed, nlive = carry_over(base, group)
    K = sk.K
    say(f'{len(group)} classes, {len(W)} windows, K {K}: {int(fixed.sum())} states with one old partner, '
        f'{int((nlive == 0).sum())} with none, {int((nlive > 1).sum())} with several')
    PA = S.build_product_arrays(W, sk)
    st, s, t, w = weights(PA, phi1, D)
    say(f'product: {PA.nverts} vertices, {len(st)} step edges')
    ev, ok, _ = S.exact_slack(PA, phi1.astype(float) / D, D)
    say(f'carried-over phi: exact max cycle mean {float(ev):.4e} (certified {ok})')
    cycles, npass, conv = positive_cycles(PA.nverts, s, t, w, passes=int(os.environ.get('PASSES', '60')))
    say(f'Bellman-Ford: {npass} passes, converged {conv}; {len(cycles)} distinct positive cycles')
    if cycles:
        E = np.unique(np.concatenate(cycles))
        ks = np.unique(np.concatenate([PA.k[st[E]], PA.kk[st[E]]]))
        lens = np.array([len(c) for c in cycles])
        say(f'  cycle lengths: min {lens.min()}, median {int(np.median(lens))}, max {lens.max()}; '
            f'{len(E)} distinct edges, {len(np.unique(np.r_[s[E], t[E]]))} vertices, {len(ks)} skeleton states '
            f'({int(fixed[ks].sum())} with a unique old partner, {int((nlive[ks] == 0).sum())} with none, '
            f'{int((nlive[ks] > 1).sum())} with several)')
        wc = np.array([int(w[c].sum()) for c in cycles])
        say(f'  cycle weights (units 1/D): min {wc.min()}, median {int(np.median(wc))}, max {wc.max()}; '
            f'max mean {float((wc / lens).max()) / D:.3e}')
    np.savez_compressed(out, cycles=np.array([len(c) for c in cycles]), edges=np.concatenate(cycles) if cycles else np.zeros(0),
                        fixed=fixed, nlive=nlive)


if __name__ == '__main__':
    main(*sys.argv[1:])
