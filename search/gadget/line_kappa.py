"""V2 (ROADMAP, impossibility plan): the exact density cost of glue along line defects.

Strip transfer graphs as in strip_wire.py: w free rows between two copies of one density-1/2
background, rows -2, -1 and w, w+1 fixed.  Each edge adds a column with weight
wd = live cell-phases of the middle column - w + slab correction (the background slab between
stacked strips, strip_wire.slab_excess), and glue g = number of glue pair windows centred in the
middle column at rows -1 .. w, counted in both phase orders as in p2_glue_cylinder.py (glue =
admissible and outside A2; the class status does not depend on the phase order, so a glue cell
counts 2).  A lamination by these strips has density 1/2 + mean(wd) / (2 H) and glue frequency
mean(g) / (2 H) per lamination period of H rows, so
  kappa_line = min over cycles with glue of sum(-wd) / sum(g)
is the largest kappa with density <= 1/2 - kappa * glue frequency on every lamination with this
strip (Dinkelbach on the ratio, integer Bellman-Ford; heaviest cycle mean of wd <= 0 is checked
first).  dead|dead strips: heaviest cycle mean of live - w (a 2-row dead slab leaves 2 cell-phases
per column of slack in a lamination).
usage (from search/gadget): python3 line_kappa.py [WMAX]"""
import os
import sys
import time
from fractions import Fraction as F
from math import gcd
import numpy as np
sys.path.insert(0, '..')
import p2sat as ps
import strip_wire as sw

CASES = ([('vstripes:0,0', f'vstripes:{o},0') for o in (0, 1)]
         + [(f'hstripes:0,{a}', f'hstripes:0,{b}') for a in (0, 1) for b in (0, 1)]
         + [('dvstripes:0,0', f'dvstripes:{o},0') for o in range(4)]
         + [('dhstripes:0,0', f'dhstripes:0,{o}') for o in range(4)])


def tables():
    cwd = os.getcwd()
    os.chdir('..')
    from p2_family_core import tables as t
    from p2_thin_colgen import row_codes
    _, ok, adm = t()
    ok2 = ok.copy()
    ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
    code = row_codes()
    import p2_glue_family as pf
    os.chdir(cwd)
    return adm[code], (adm & ~ok2)[code], pf


def build(good, glue, w, bot, top):
    _, Gb, oxb, oyb = bot
    _, Gt, oxt, oyt = top
    q = Gb.shape[2] * Gt.shape[2] // gcd(Gb.shape[2], Gt.shape[2])
    src, dst, wt, gl = [], [], [], []
    live = np.array([bin(m).count('1') for m in range(1 << (2 * w))], dtype=np.int64)
    for x in range(q):
        lo = (sw.bg_row(Gb, oxb, oyb, -2, x), sw.bg_row(Gb, oxb, oyb, -1, x))
        hi = (sw.bg_row(Gt, oxt, oyt - w, w, x), sw.bg_row(Gt, oxt, oyt - w, w + 1, x))
        B = sw.bands(good, w, lo, hi)
        if len(B) == 0:
            continue
        rows = np.column_stack([np.full(len(B), lo[0]), np.full(len(B), lo[1]), B,
                                np.full(len(B), hi[0]), np.full(len(B), hi[1])])
        g = np.zeros(len(B), dtype=np.int64)
        for y in range(1, w + 3):                      # rows -1 .. w are columns 1 .. w + 2
            g += glue[rows[:, y - 1], rows[:, y], rows[:, y + 1]]
        L, M, R = sw.columns(B, w)
        sh = 1 << (2 * w)
        src.append(((x - 1) % q) * sh * sh + L + M * sh)
        dst.append(x * sh * sh + M + R * sh)
        wt.append(live[M] - w)
        gl.append(2 * g)
    if not src:
        return None
    return np.concatenate(src), np.concatenate(dst), np.concatenate(wt), np.concatenate(gl), q


def show_cycle(G, cyc, w):
    a, b = sw.draw(G.nodes, G.src[cyc].tolist(), w)
    return "   phase 0:\n" + a + "\n   phase 1:\n" + b


def case(pf, good, glue, w, bots, tops):
    bot, top = sw.parse_bg(bots), sw.parse_bg(tops)
    t0 = time.time()
    r = build(good, glue, w, bot, top)
    tag = f"w = {w}, {bots} | {tops}"
    if r is None:
        print(f"{tag}: no states", flush=True)
        return None
    src, dst, wt, g, q = r
    G = pf.Graph(src, dst)
    if G.empty:
        print(f"{tag}: no bi-infinite walks", flush=True)
        return None
    if bot[0] == 'dead':
        lam, cyc, _ = G.max_mean(wt[G.e])
        print(f"{tag}: {len(G.nodes)} states; heaviest cycle mean of live - w = {lam} "
              f"(cycle length {len(cyc)}) ({time.time() - t0:.0f}s)", flush=True)
        return lam
    corr = sw.slab_excess(bot[1], top[3], bot[3])
    wd, lg = wt[G.e] + corr, g[G.e]
    c, _ = G.positive_cycle(wd)
    if c is not None:
        print(f"{tag}: POSITIVE CYCLE of wd (check!)", flush=True)
        return None
    gmax, gcyc, _ = G.max_mean(lg)
    if gmax == 0:
        print(f"{tag}: {len(G.nodes)} states; no cycle carries glue ({time.time() - t0:.0f}s)", flush=True)
        return 'inf'
    cyc = gcyc
    kap = F(int(-wd[cyc].sum()), int(lg[cyc].sum()))
    while True:
        c, _ = G.positive_cycle(kap.denominator * wd + kap.numerator * lg)
        if c is None:
            break
        cyc, kap = c, F(int(-wd[c].sum()), int(lg[c].sum()))
    H = w + 2                                            # a lamination period (slab of 2 rows)
    print(f"{tag}: {len(G.nodes)} states; largest glue frequency on a cycle {gmax / (2 * H)} (per "
          f"{H}-row period); kappa_line = {kap} = {float(kap):.6f}, cycle of length {len(cyc)} "
          f"(deficit {int(-wd[cyc].sum())}, glue {int(lg[cyc].sum())}) ({time.time() - t0:.0f}s)", flush=True)
    if len(cyc) <= 24:
        print(show_cycle(G, cyc, w), flush=True)
    return kap


def main():
    wmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    good, glue, pf = tables()
    out = {}
    for w in range(1, wmax + 1):
        print(f"=== dead | dead, w = {w}", flush=True)
        case(pf, good, glue, w, 'dead', 'dead')
    for bots, tops in CASES:
        print(f"=== {bots} | {tops}", flush=True)
        for w in range(1, wmax + 1):
            out[(bots, tops, w)] = case(pf, good, glue, w, bots, tops)
    fin = [v for v in out.values() if isinstance(v, F)]
    print(f"summary: {len(fin)} strips with glue cycles; smallest kappa_line "
          f"{min(fin) if fin else None}; zero-cost glue lines: {sum(1 for v in fin if v == 0)}", flush=True)
    for key, v in out.items():
        if isinstance(v, F):
            print(f"  {key[0]} | {key[1]} w = {key[2]}: {v}", flush=True)


if __name__ == '__main__':
    main()
