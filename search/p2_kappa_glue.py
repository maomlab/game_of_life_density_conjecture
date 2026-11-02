"""The glue of the kappa* minimizers: in the families (2,1), (3,1), (3,2), (4,1), (5,1)
(p2_glue_family.py) and on the cylinders w = 4, 5, 6 (p2_glue_cylinder.py), with the allowed set
extended by the windows of all density-1/2 cylinder orbits w <= 6, find the cycle attaining kappa*
(density <= 1/2 - kappa* x glue frequency) and collect its glue 3x3 windows.  They are saved to
logs/p2_kappa_glue_33.npy (code, occurrences * 156e6, glue flag 1) for p2_glue_torus.py (PATS=):
if such a window occurs in a density-1/2 orbit, it is not glue and kappa* was an artefact of an
incomplete allowed set; if not, the nearly pure glue phases that set kappa* are made of real glue.
usage: python3 p2_kappa_glue.py      (run from search/)"""
import sys
from collections import Counter
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, 'strip')
from strip2 import gen_edges
import p2_glue_family as pf
import p2_glue_cylinder as pc

W, ok, adm = pf.allowed_table((2, 3, 4, 5, 6))
print(f"3x3: {int(ok.sum())} allowed windows (tori <= 32, cylinders w <= 6)", flush=True)


def kappa_cycle(G, lw, lg, m):
    _, cyc, _ = G.max_mean(lg)
    kap = F(int((m - lw[cyc]).sum()), int(lg[cyc].sum()))
    while True:
        c, _ = G.positive_cycle(kap.denominator * (lw - m) + kap.numerator * lg)
        if c is None:
            return kap, cyc
        cyc, kap = c, F(int((m - lw[c]).sum()), int(lg[c].sum()))


codes = Counter()
for a, b in [(2, 1), (3, 1), (3, 2), (4, 1), (5, 1)]:
    src, dst, wt, g, U, V, r = pf.debruijn(a, b, W, ok, adm)
    G = pf.Graph(src, dst)
    kap, cyc = kappa_cycle(G, wt[G.e], g[G.e], 1)
    E = G.e[cyc]
    got = Counter()
    for A, B in ((U, V), (V, U)):
        p = np.zeros(len(E), dtype=np.int64)
        for n, (wi, wj, t) in enumerate(W):
            p |= (((A[E] if t == 0 else B[E]) >> (r + b * wi - a * wj)) & 1) << n
        got.update(p[~ok[p]].tolist())
    codes.update(got)
    print(f"family ({a},{b}): kappa* = {kap}, cycle of length {len(E)}, density "
          f"{F(int(wt[E].sum()), 2 * len(E))}, {sum(got.values())} glue windows, {len(got)} distinct", flush=True)
for w in (4, 5, 6):
    nb = 2 * w
    mask = (1 << nb) - 1
    src, dst = gen_edges(w, 2)
    keep = pc.on_cycles(src, dst)
    src, dst = src[keep], dst[keep]
    A, B, C = src >> nb, src & mask, dst & mask
    wt = np.array([bin(x).count('1') for x in range(1 << nb)], dtype=np.int64)[B]
    g = pc.window_counts([A, B, C], [-1, 0, 1], W, w, ~ok)
    G = pf.Graph(src, dst)
    kap, cyc = kappa_cycle(G, wt[G.e], g[G.e], w)
    E = G.e[cyc]
    got = Counter()
    for rr in range(w):
        for order in (0, 1):
            p = np.zeros(len(E), dtype=np.int64)
            for n, (wi, wj, t) in enumerate(W):
                col = {-1: A, 0: B, 1: C}[wj][E]
                p |= ((col >> (((t + order) % 2) * w + (rr + wi) % w)) & 1) << n
            got.update(p[~ok[p]].tolist())
    codes.update(got)
    print(f"cylinder w={w}: kappa* = {kap}, cycle of length {len(E)}, density "
          f"{F(int(wt[E].sum()), 2 * w * len(E))}, {sum(got.values())} glue windows, {len(got)} distinct", flush=True)
P = np.array(sorted(codes), dtype=np.int64)
np.save('logs/p2_kappa_glue_33.npy', np.stack([P, np.array([codes[q] for q in P.tolist()]) * 156_000_000,
                                               np.ones(len(P), dtype=np.int64)], axis=1))
print(f"{len(P)} distinct glue windows saved to logs/p2_kappa_glue_33.npy", flush=True)
