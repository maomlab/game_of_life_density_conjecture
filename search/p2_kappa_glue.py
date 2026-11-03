"""The glue of the kappa* minimizers: in the families (2,1), (3,1), (3,2), (4,1), (5,1)
(p2_glue_family.py) and on the cylinders w = 4, 5, 6 (p2_glue_cylinder.py), with the allowed set
extended by the windows of all density-1/2 cylinder orbits w <= 6, find the cycle attaining kappa*
(density <= 1/2 - kappa* x glue frequency) and collect its glue 3x3 windows.  They are saved to
logs/p2_kappa_glue_33.npy (code, occurrences * 156e6, glue flag 1) for p2_glue_torus.py (PATS=):
if such a window occurs in a density-1/2 orbit, it is not glue and kappa* was an artefact of an
incomplete allowed set; if not, the nearly pure glue phases that set kappa* are made of real glue.
As a module: minimizer_glue(W, ok, adm) and, for the 3x4 window (cylinders only, both orientations),
cylinder_minimizer_glue(W, ok) (used by p2_genuine_closure.py).
FAMILIES=2,1;3,1;... replaces the list of families (also in p2_genuine_closure.py).
usage: [FAMILIES=..] python3 p2_kappa_glue.py      (run from search/)"""
import os
import sys
from collections import Counter
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, 'strip')
from strip2 import gen_edges
import p2_glue_family as pf
import p2_glue_cylinder as pc

FAMILIES = [tuple(int(v) for v in f.split(',')) for f in os.environ['FAMILIES'].split(';')] \
    if os.environ.get('FAMILIES') else [(2, 1), (3, 1), (3, 2), (4, 1), (5, 1)]
WIDTHS = (4, 5, 6)


def kappa_cycle(G, lw, lg, m):
    _, cyc, _ = G.max_mean(lg)
    kap = F(int((m - lw[cyc]).sum()), int(lg[cyc].sum()))
    while True:
        c, _ = G.positive_cycle(kap.denominator * (lw - m) + kap.numerator * lg)
        if c is None:
            return kap, cyc
        cyc, kap = c, F(int((m - lw[c]).sum()), int(lg[c].sum()))


_cyl = {}


def minimizer_glue(W, ok, adm, verbose=True):
    """{system: (kappa*, cycle length, density, Counter of the glue windows of the minimizer)}."""
    out = {}
    for a, b in FAMILIES:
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
        out[f"family ({a},{b})"] = (kap, len(E), F(int(wt[E].sum()), 2 * len(E)), got)
    for w in WIDTHS:
        nb = 2 * w
        mask = (1 << nb) - 1
        if w not in _cyl:                     # the column-pair graph does not depend on ok
            src, dst = gen_edges(w, 2)
            keep = pc.on_cycles(src, dst)
            _cyl[w] = (src[keep], dst[keep])
        src, dst = _cyl[w]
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
        out[f"cylinder w={w}"] = (kap, len(E), F(int(wt[E].sum()), 2 * w * len(E)), got)
    if verbose:
        for name, (kap, L, d, got) in out.items():
            print(f"{name}: kappa* = {kap}, cycle of length {L}, density {d}, {sum(got.values())} glue "
                  f"windows, {len(got)} distinct", flush=True)
    return out


_steps = {}


def cylinder_minimizer_glue(W, ok, widths=WIDTHS, verbose=True):
    """For a window that is not square (3x4): on the cylinders of the given widths, with the 4-cell
    side along the walk (horizontal period w) and across it (vertical period w), {system: (kappa*,
    cycle length, density, Counter of the glue windows of the minimizer)}."""
    out = {}
    for w in widths:
        for along4 in (True, False):
            if (w, along4) not in _steps:        # the step graph and window codes do not depend on ok
                ns, nd, wt, cols, offs = pc.step_graph(w, along4)
                Wa = W if along4 else [(wj, wi, t) for (wi, wj, t) in W]
                _steps[(w, along4)] = (ns, nd, wt, pc.window_codes(cols, offs, Wa, w))
            ns, nd, wt, codes = _steps[(w, along4)]
            g = sum((~ok[p]).astype(np.int64) for p in codes)
            G = pf.Graph(ns, nd)
            if not g[G.e].any():
                continue
            kap, cyc = kappa_cycle(G, wt[G.e], g[G.e], w)
            E = G.e[cyc]
            got = Counter()
            for p in codes:
                got.update(p[E][~ok[p[E]]].tolist())
            out[f"cylinder w={w} {'horizontal' if along4 else 'vertical'}"] = (
                kap, len(E), F(int(wt[E].sum()), 2 * w * len(E)), got)
    if verbose:
        for name, (kap, L, d, got) in out.items():
            print(f"{name}: kappa* = {kap}, cycle of length {L}, density {d}, {sum(got.values())} glue "
                  f"windows, {len(got)} distinct", flush=True)
    return out


def main():
    W, ok, adm = pf.allowed_table((2, 3, 4, 5, 6))
    print(f"3x3: {int(ok.sum())} allowed windows (tori <= 32, cylinders w <= 6)", flush=True)
    res = minimizer_glue(W, ok, adm)
    codes = Counter()
    for *_, got in res.values():
        codes.update(got)
    P = np.array(sorted(codes), dtype=np.int64)
    np.save('logs/p2_kappa_glue_33.npy', np.stack([P, np.array([codes[q] for q in P.tolist()]) * 156_000_000,
                                                   np.ones(len(P), dtype=np.int64)], axis=1))
    print(f"{len(P)} distinct glue windows saved to logs/p2_kappa_glue_33.npy", flush=True)


if __name__ == '__main__':
    main()
