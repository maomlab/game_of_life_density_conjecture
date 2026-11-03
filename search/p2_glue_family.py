"""Glue in the translation families: the exact trade-off between density and glue.

A configuration invariant under a primitive vector (a, b) is a word along d = b i - a j, on which
Life acts as a one-dimensional rule with neighbours at the offsets b di - a dj (radius r = |a| + |b|).
A period-2 history is then a bi-infinite walk in a de Bruijn graph (as in p2_vector_maxmean.py for
(s, 1); states: 2r consecutive cells of both phases; edges: windows of 2r + 1 cells obeying the
rule at the centre in both phases).  The 3x3 pair window at the centre, in
either phase order, is a function of the edge, so each edge carries wt = live centre cells over the
two phases (density = mean wt / 2) and g = number of the two windows that are glue (glue frequency
= mean g / 2), with glue as in p2_glue_cluster.py: mixed windows that are neither static,
complementary, nor seen in a density-1/2 orbit on a torus with at most 32 cells.  Densities and
glue frequencies of periodic histories are cycle means, so every question below is an exact
maximal-cycle-mean or minimal-ratio-cycle problem, solved by Bellman-Ford positive-cycle detection
with Dinkelbach updates (integer arithmetic, no LP, no torus-size limit):
  - largest density with no glue, with glue in every window, and overall;
  - largest glue frequency at density exactly 1/2 (cycles of tight edges of the density potential);
  - kappa* = largest kappa with density + kappa * glue frequency <= 1/2 on every history, the exact
    density cost of glue in the family (the 3x3 LP relaxation allows density 1/2 + phi/4 instead);
  - the upper envelope of (glue frequency, density) over cycles, by a sweep of density + mu * glue.
usage: python3 p2_glue_family.py A,B [A,B ...]      (S alone means S,1; run from search/)"""
import sys
import time
from fractions import Fraction as F
import numpy as np
from p2avg_lp import setup
from certlib import admissible_patterns
from p2_coboundary import patterns


def allowed_table(cyl=(), cols=3, rows=3):
    """Boolean table over the 2^(2 cols rows) patterns of the pair window (2^18 for 3x3): static,
    complementary, genuine (density-1/2 orbits on tori with at most 32 cells, and on the cylinders
    of the widths in cyl)."""
    W, cons, _ = setup(cols, rows)
    half = cols * rows
    mask = (1 << half) - 1
    pats = admissible_patterns(W, cons)
    G, _ = patterns(cols, rows, 32)
    if cyl:
        from p2_critical import cyl_patterns
        G = np.unique(np.concatenate([G, cyl_patterns(cols, rows, list(cyl))]), axis=0)
    gen = np.unique((G.astype(np.int64) << np.arange(2 * half, dtype=np.int64)).sum(axis=1))
    lo, hi = pats & mask, pats >> half
    ok = np.zeros(1 << (2 * half), dtype=bool)
    ok[pats[(lo == hi) | ((lo ^ hi) == mask) | np.isin(pats, gen)]] = True
    adm = np.zeros(1 << (2 * half), dtype=bool)
    adm[pats] = True
    return W, ok, adm


def debruijn(a, b, W, ok, adm):
    r = abs(a) + abs(b)
    L = 2 * r + 1
    # with multiplicity: for (2, 1) two neighbours are the same cell of the row, for (1, 1) the cell
    # itself is counted twice
    offs = [b * di - a * dj for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)]
    w = np.arange(1 << L, dtype=np.int64)
    cnt = sum((w >> (r + o)) & 1 for o in offs)
    ctr = (w >> r) & 1
    nxt = np.where(ctr == 1, (cnt == 2) | (cnt == 3), cnt == 3).astype(np.int64)
    # pairs (U, V) of words with V = F(U) and U = F(V) at the centre, in chunks of about 2^24 pairs
    out = []
    for c0 in (0, 1):
        for c1 in (0, 1):
            us = w[(ctr == c0) & (nxt == c1)]
            vs = w[(ctr == c1) & (nxt == c0)]
            step = max(1, (1 << 24) // max(1, len(vs)))
            for k in range(0, len(us), step):
                U = np.repeat(us[k:k + step], len(vs)); V = np.tile(vs, len(us[k:k + step]))
                g = np.zeros(len(U), dtype=np.int64)
                real = np.ones(len(U), dtype=bool)
                for A, B in ((U, V), (V, U)):        # phase orders (x, F x) and (F x, x)
                    p = np.zeros(len(U), dtype=np.int64)
                    for n, (wi, wj, t) in enumerate(W):
                        p |= (((A if t == 0 else B) >> (r + b * wi - a * wj)) & 1) << n
                    real &= adm[p]
                    g += ~ok[p]
                # an edge enforces the rule only at its centre; one whose window breaks a partial
                # constraint elsewhere lies on no cycle (cycles are real configurations): dropped
                out.append((U[real], V[real], g[real]))
    U = np.concatenate([o[0] for o in out]); V = np.concatenate([o[1] for o in out])
    g = np.concatenate([o[2] for o in out])
    wt = ((U >> r) & 1) + ((V >> r) & 1)
    mask = (1 << (L - 1)) - 1
    src = (U & mask) | ((V & mask) << (L - 1))
    dst = (U >> 1) | ((V >> 1) << (L - 1))
    return src, dst, wt, g, U, V, r


class Graph:
    """Edges sorted by target, restricted to the nodes that lie on cycles of the subgraph."""

    def __init__(self, src, dst, keep=None):
        e = np.arange(len(src)) if keep is None else np.flatnonzero(keep)
        nodes = np.unique(np.r_[src[e], dst[e]])
        while True:                                   # drop nodes without an in- or out-edge
            has_out = np.isin(nodes, src[e]); has_in = np.isin(nodes, dst[e])
            live = nodes[has_out & has_in]
            if len(live) == len(nodes):
                break
            nodes = live
            e = e[np.isin(src[e], nodes) & np.isin(dst[e], nodes)]
        self.empty = len(e) == 0
        if self.empty:
            return
        o = np.argsort(dst[e], kind='stable')
        self.e = e[o]
        self.nodes = nodes
        self.src = np.searchsorted(nodes, src[self.e])
        self.dst = np.searchsorted(nodes, dst[self.e])
        self.st = np.flatnonzero(np.r_[True, self.dst[1:] != self.dst[:-1]])
        self.tg = self.dst[self.st]
        self.seg = np.repeat(np.arange(len(self.st)), np.diff(np.r_[self.st, len(self.e)]))

    def positive_cycle(self, ww, max_iter=1 << 16):
        """A cycle (local edge indices) of positive weight, or None and a potential h with
        ww + h[src] - h[dst] <= 0 on every edge."""
        h = np.zeros(len(self.nodes), dtype=np.int64)
        pred = np.full(len(self.nodes), -1)
        for it in range(max_iter):
            vals = h[self.src] + ww
            best = np.maximum.reduceat(vals, self.st)
            upd = best > h[self.tg]
            if not upd.any():
                return None, h
            idx = np.flatnonzero(vals == best[self.seg])
            first = idx[np.r_[True, self.seg[idx][1:] != self.seg[idx][:-1]]]
            pred[self.tg[upd]] = first[upd]
            h[self.tg[upd]] = best[upd]
            if it % 16 == 15:
                for v in self.tg[upd][:8].tolist():
                    seen, path, node = {}, [], v
                    while pred[node] >= 0 and node not in seen and len(path) <= len(self.nodes):
                        seen[node] = len(path)
                        path.append(pred[node])
                        node = self.src[pred[node]]
                    if node in seen:
                        cyc = path[seen[node]:][::-1]         # predecessors: reverse to walk order
                        if ww[cyc].sum() > 0:
                            return np.array(cyc), None
        raise RuntimeError("no convergence")

    def max_mean(self, w):
        """Exact maximal cycle mean of the integer weights w (local edge order) and a cycle attaining it."""
        cyc = self.any_cycle()
        lam = F(int(w[cyc].sum()), len(cyc))
        while True:
            c, h = self.positive_cycle(lam.denominator * w - lam.numerator)
            if c is None:
                return lam, cyc, h
            cyc, lam = c, F(int(w[c].sum()), len(c))

    def any_cycle(self):
        node, seen, path = 0, {}, []
        out = np.full(len(self.nodes), -1)
        out[self.src] = np.arange(len(self.e))
        while node not in seen:
            seen[node] = len(path)
            path.append(out[node])
            node = self.dst[out[node]]
        return np.array(path[seen[node]:])


def word(cyc, G, U, V, r):
    """The phase words along a cycle (edges in walk order)."""
    e = G.e[cyc]
    a = "".join(str(int((U[k] >> r) & 1)) for k in e)
    b = "".join(str(int((V[k] >> r) & 1)) for k in e)
    return a, b


def describe(name, lam_cyc, G, wt, g, U, V, r):
    lam, cyc = lam_cyc[:2]
    d, phi = F(int(wt[G.e[cyc]].sum()), 2 * len(cyc)), F(int(g[G.e[cyc]].sum()), 2 * len(cyc))
    a, b = word(cyc, G, U, V, r)
    w = f"; words {a} / {b}" if len(cyc) <= 40 else ""
    print(f"  {name}: {lam} = {float(lam):.6f} (cycle of length {len(cyc)}: density {d}, glue {phi}{w})",
          flush=True)


def main():
    t0 = time.time()
    W, ok, adm = allowed_table()
    print(f"3x3 pair windows: {int(ok.sum())} allowed of {int(adm.sum())} admissible ({time.time() - t0:.0f}s)",
          flush=True)
    for arg in sys.argv[1:]:
        a, b = (int(v) for v in arg.split(",")) if "," in arg else (int(arg), 1)
        src, dst, wt, g, U, V, r = debruijn(a, b, W, ok, adm)
        print(f"({a},{b}): {len(src)} edges; glue windows on {np.mean(g > 0):.3f} of the edges "
              f"({time.time() - t0:.0f}s)", flush=True)
        G = Graph(src, dst)
        lw, lg = wt[G.e], g[G.e]
        dens = G.max_mean(lw)
        describe("largest density (x2)", dens, G, wt, g, U, V, r)
        assert dens[0] <= 1
        _, h = G.positive_cycle(lw - 1)
        tight = np.zeros(len(src), dtype=bool)
        tight[G.e[lw - 1 + h[G.src] - h[G.dst] == 0]] = True
        T = Graph(src, dst, tight)
        if not T.empty:
            describe("largest glue frequency (x2) at density 1/2", T.max_mean(g[T.e]), T, wt, g, U, V, r)
        for nm, keep in (("no glue", g == 0), ("glue in some window", g >= 1), ("glue in both windows", g == 2)):
            S = Graph(src, dst, keep)
            if S.empty:
                print(f"  largest density (x2), {nm}: no cycle", flush=True)
            else:
                describe(f"largest density (x2), {nm}", S.max_mean(wt[S.e]), S, wt, g, U, V, r)
        gl = G.max_mean(lg)
        describe("largest glue frequency (x2)", gl, G, wt, g, U, V, r)
        if gl[0] > 0:
            # kappa* = min over glue cycles of sum(1 - wt) / sum(g): Dinkelbach on the ratio
            cyc = gl[1]
            kap = F(int((1 - lw[cyc]).sum()), int(lg[cyc].sum()))
            while True:
                c, _ = G.positive_cycle(kap.denominator * (lw - 1) + kap.numerator * lg)
                if c is None:
                    break
                cyc, kap = c, F(int((1 - lw[c]).sum()), int(lg[c].sum()))
            d, phi = F(int(lw[cyc].sum()), 2 * len(cyc)), F(int(lg[cyc].sum()), 2 * len(cyc))
            a, b = word(cyc, G, U, V, r)
            w = f"; words {a} / {b}" if len(cyc) <= 40 else ""
            print(f"  kappa* = {kap} = {float(kap):.6f}: density <= 1/2 - kappa* x glue frequency, "
                  f"equality on a cycle of length {len(cyc)} (density {d}, glue {phi}{w})", flush=True)
        print("  envelope: mu, max of density + mu * glue, at (glue, density)", flush=True)
        for mu in (F(-1), F(-1, 4), F(1, 8), F(1, 4), F(1, 2), F(1), F(2), F(8)):
            lam, cyc, _ = G.max_mean(mu.denominator * lw + mu.numerator * lg)
            d, phi = F(int(lw[cyc].sum()), 2 * len(cyc)), F(int(lg[cyc].sum()), 2 * len(cyc))
            print(f"    mu={str(mu):>5}: {float(lam / (2 * mu.denominator)):.6f} at glue {phi} "
                  f"({float(phi):.4f}), density {d} ({float(d):.4f}), cycle length {len(cyc)}", flush=True)
        print(f"  ({time.time() - t0:.0f}s)", flush=True)


if __name__ == "__main__":
    main()
