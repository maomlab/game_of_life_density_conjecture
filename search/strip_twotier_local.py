"""B.5 ([BS] T.1, def:reset with a localized pruning tier; 2026-12-12): size of the two-tier skeleton
whose pruning tier is idle in sector mode.

Per side (up, down) the state is (s, p):
  s  a state of the sector automaton E_D(A) in reset form: where it would reject, it restarts from its
     start state reading the current letter (sector step / reset);
  p  None (idle) or (q, cnt): q a state of the pruning automaton E_D2(A u X) started from its start
     state (all frontiers) at the last reset, cnt the number of sector steps since then.  It returns to
     idle after r consecutive sector steps.  Rejects only when q does.
Sound: the pruning automaton started at its start state at any column is sound (the suffix of an open
strip is an open strip), and the sector tier never rejects.  In sector mode the state is the sector
state alone, so the sector part of the product is the plain sector product; only excursions add
vertices [BS sec:twotier].  Compare F.2 (`strip_twotier.py`: the pruning tier runs everywhere).

usage: python3 search/strip_twotier_local.py SECTOR.json X_HEX[,..] D D2 R [OUT_TABLE.npy]"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import pairwin  # noqa: E402
from gol_density import strips as S  # noqa: E402


def localized(sec, P, r):
    def fn(st, g):
        s, p = st
        n = sec.step(s, g)
        rs = sec.dead(n)
        if rs:
            n = sec.step(0, g)
            if sec.dead(n):
                n = 0
        if p is None:
            if not rs:
                return (n, None)
            q = P.step(0, g)
            return S.DEAD if P.dead(q) else (n, (q, 0))
        q, cnt = p
        q2 = P.step(q, g)
        if P.dead(q2):
            return S.DEAD
        if rs:
            return (n, (q2, 0))
        return (n, None) if cnt + 1 >= r else (n, (q2, cnt + 1))
    return S.Skeleton(fn, (0, None), f'loc{r}({sec.label}|{P.label})')


def main(sector_json, xs, d, d2, r, out=None):
    d, d2, r = int(d), int(d2), int(r)
    t0 = time.time()
    canon = pairwin.canon_table()
    adm = np.flatnonzero(pairwin.admissible_table())
    X = sorted({int(canon[int(x, 16)]) for x in xs.split(',')})
    A = sorted({int(canon[int(c)]) for c in json.load(open(sector_json))} - set(X))
    WA = np.intersect1d(pairwin.class_members(A), adm)
    W = np.intersect1d(pairwin.class_members(A + X), adm)
    up = localized(S.extension_skeleton(WA, d, 'up'), S.extension_skeleton(W, d2, 'up'), r)
    dn = localized(S.extension_skeleton(WA, d, 'down'), S.extension_skeleton(W, d2, 'down'), r)
    print(f'A {len(A)} classes, X {[hex(x) for x in X]}; automata built ({time.time() - t0:.0f}s)', flush=True)
    tu, td = S.skeleton_table(up), S.skeleton_table(dn)
    idle_u = sum(1 for st in up.states if st != S.DEAD and st[1] is None)
    idle_d = sum(1 for st in dn.states if st != S.DEAD and st[1] is None)
    print(f'sides: up K {tu.shape[0]} ({idle_u} idle), down K {td.shape[0]} ({idle_d} idle) ({time.time() - t0:.0f}s)', flush=True)
    sk = S.product_skeleton(up, dn)
    tab = S.skeleton_table(sk)
    if out:
        np.save(out, tab)
    PA = S.build_product_arrays(W, sk)
    m, n = PA.nedges, PA.nverts
    G = sp.csr_matrix((np.ones(m), (PA.src, PA.dst)), shape=(n, n))
    _, lab = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(lab)
    oncyc = int(((lab[PA.src] == lab[PA.dst]) & ((sz[lab[PA.src]] > 1) | (PA.src == PA.dst))).sum())
    # sector-mode vertices: both sides idle
    idle = np.zeros(sk.K, dtype=bool)
    for i, st in enumerate(sk.states):
        if st != S.DEAD:
            a, b = st
            idle[i] = up.states[a][1] is None and dn.states[b][1] is None
    vin = idle[np.maximum(PA.vk, 0)] & idle[np.maximum(PA.vkk, 0)]
    print(f'two-tier E{d}(A)o x loc{r} E{d2}(A u X): K {tab.shape[0]} ({int(idle.sum())} both idle), {n} vertices '
          f'({int(vin.sum())} in sector mode), {m} product edges, {oncyc} on cycles ({time.time() - t0:.0f}s)', flush=True)


if __name__ == '__main__':
    main(*sys.argv[1:])
