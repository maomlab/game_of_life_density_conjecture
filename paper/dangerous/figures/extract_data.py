"""Data for the figures of dangerous_configurations.tex, copied out of the search logs so that the
figure scripts run without the search environment.
  - allowed33.json: the closed 3x3 allowed set (1191 pair-window codes; bit n = cell W[n] of
    p2avg_lp.setup(3, 3): (dx, dy, t) for t in (0, 1), dy, dx in (-1, 0, 1));
  - crystals.json: the kappa* minimizers of the families (search/logs/p2_kappa_family_cert*.log),
    with the glue count per word position recomputed from the allowed set (checked against the log);
  - orbit41.json: the deficit-1 orbit on <(41,0),(16,1)> with 56 glue windows of 82;
  - halforbit.json: a density-1/2 orbit (the 25-cell torus <(5,0),(0,5)> example of the main paper,
    paper/figures/stack_p2.json), with its glue count (0);
  - tori.json: classes of tori per N and how each was decided (search/logs/p2_kappa_tori_*.log).
usage (from search/, about 4 min for the allowed set):
  CYL=2,3,4,5,6 EXTRA=logs/p2_extra_allowed_33.npy python3 ../paper/dangerous/figures/extract_data.py
With A1=1: the allowed set A1 (logs/p2_allowed_A1_extra.npy added) and the family certificates relative
to it (logs/p2_kappa_family_cert_A1_full*.log)."""
import json
import os
import re
import sys

import numpy as np

OUT = os.path.dirname(os.path.abspath(__file__))
sys.argv = ['p2_glue_cluster.py', '3', '3', '9']
sys.path.insert(0, os.getcwd())
import p2_glue_cluster as C           # noqa: E402  (module setup builds the allowed set)

A1 = bool(os.environ.get('A1'))        # the allowed set A1: the closure over cylinders of width <= 9
ALLOWED = sorted(set(int(p) for p in C.ALLOWED) |
                 (set(np.load('logs/p2_allowed_A1_extra.npy').tolist()) if A1 else set()))
AL = set(ALLOWED)
W = [tuple(q) for q in C.W]
assert W[0] == (-1, -1, 0) and len(W) == 18
json.dump({"codes": ALLOWED, "cells": W}, open(f"{OUT}/allowed33.json", "w"))
print(len(ALLOWED), "allowed codes")


def code(x, i, j, tau):
    """x[t][j][i] on a periodic patch; the pair window at (i, j) with phases (tau, tau+1)."""
    T, H, L = len(x), len(x[0]), len(x[0][0])
    return sum(int(x[(t + tau) % 2][(j + dy) % H][(i + dx) % L]) << n for n, (dx, dy, t) in enumerate(W))


def glue_map(x):
    H, L = len(x[0]), len(x[0][0])
    return [[[int(code(x, i, j, tau) not in AL) for i in range(L)] for j in range(H)] for tau in (0, 1)]


# --- family crystals from the certificate logs
crys = {}
LOGS = (("logs/p2_kappa_family_cert_A1_full.log", "logs/p2_kappa_family_cert_A1_full_r8.log",
         "logs/p2_kappa_family_cert_A1_full_r9.log", "logs/p2_kappa_family_cert_A1_full_r10.log") if A1 else
        ("logs/p2_kappa_family_cert.log", "logs/p2_kappa_family_cert_r7.log",
         "logs/p2_kappa_family_cert_r89.log", "logs/p2_kappa_family_cert_r10.log"))
for f in LOGS:
    lines = open(f).read().splitlines()
    for k, ln in enumerate(lines):
        m = re.match(r'family \((\d+),(\d+)\): (\d+) states, (\d+) edges on cycles; kappa\* = (\d+)/(\d+)', ln)
        if not m:
            continue
        a, b = int(m[1]), int(m[2])
        w0 = lines[k + 2].split()[-1]
        w1 = lines[k + 3].split()[-1]
        gl = lines[k + 4].split()[-1]
        L = len(w0)
        # planar patch, period lattice: x(i, j) = w[(b i - a j) mod L]; a patch of L x L cells is periodic
        # in both directions (b i - a j changes by multiples of L)
        x = [[[int(w[(b * i - a * j) % L]) for i in range(L)] for j in range(L)] for w in (w0, w1)]
        g = glue_map(x)
        # glue per word position (both phase orders) from the patch, compared with the log
        gw = [0] * L
        for j in range(L):
            for i in range(L):
                gw[(b * i - a * j) % L] = g[0][j][i] + g[1][j][i]
        assert ''.join(map(str, gw)) == gl, (a, b)
        crys[f"{a},{b}"] = {"a": a, "b": b, "kappa": [int(m[5]), int(m[6])], "states": int(m[3]),
                            "edges": int(m[4]), "w0": w0, "w1": w1, "glue": gl}
json.dump(crys, open(f"{OUT}/crystals.json", "w"), indent=1)
print("crystals:", {k: (v["kappa"], len(v["w0"])) for k, v in crys.items()})

# --- the 41-cell orbit (scratchpad of the session that found it)
SP = os.environ.get("SP", "/private/tmp/claude-505/-Users-maom-opt-game-of-life-density-conjecture/"
                    "47877e6b-0ae3-453d-a3e4-a4f884834470/scratchpad")
o = np.load(f"{SP}/orbit_41_1_16.npy")          # [t][j=0][i], torus <(41,0),(16,1)>
row = [o[0][0].tolist(), o[1][0].tolist()]
a, s = 41, 16
# x(i, j) = row[(i - 16 j) mod 41]; the torus contains (16, 1) and (-2, 5) (the (5,2) family:
# -2 - 5*16 = -82 = 0 mod 41)
x = [[[row[t][(i - s * j) % a] for i in range(a)] for j in range(a)] for t in (0, 1)]
g = glue_map(x)
n_glue = sum(g[tau][0][i] for tau in (0, 1) for i in range(a))
live = sum(row[0]) + sum(row[1])
print("41-cell orbit: live", live, "of 82, glue windows", n_glue)
assert n_glue == (24 if A1 else 56) and live == 40
json.dump({"a": 41, "s": 16, "row": row, "glue_row": [g[0][0], g[1][0]]}, open(f"{OUT}/orbit41.json", "w"))

# --- the density-1/2 oscillator on the 8 x 14 torus that carries glue of the 1191-window list
wt = json.load(open("logs/vperiod_witness_8.json"))
X, Y = wt["X"], wt["Y"]                             # p = 8 rows x P = 14 columns, phase 0 and 1
xw = [X, Y]
AL_OLD = set(int(p) for p in C.ALLOWED)
gw_old = [[[int(code(xw, i, j, tau) not in AL_OLD) for i in range(14)] for j in range(8)] for tau in (0, 1)]
gw = glue_map(xw)
print("8x14 witness: live", sum(map(sum, X)) + sum(map(sum, Y)), "of 224; old glue",
      sum(sum(map(sum, g)) for g in gw_old), "A1 glue", sum(sum(map(sum, g)) for g in gw))
json.dump({"x": xw, "glue_old": gw_old, "glue": gw}, open(f"{OUT}/witness.json", "w"))

# --- a density-1/2 orbit, glue-free
st = json.load(open(os.path.join(OUT, "..", "..", "figures", "stack_p2.json")))
ph = st["phases"]                                  # 8 x 8 patch of a 5 x 5 torus orbit
# rebuild the 5 x 5 torus from the patch (the patch is the torus tiled)
x5 = [[r[:5] for r in p[:5]] for p in ph]
g5 = glue_map(x5)
print("density-1/2 orbit: glue windows", sum(map(sum, g5[0])) + sum(map(sum, g5[1])),
      "live", sum(map(sum, x5[0])) + sum(map(sum, x5[1])), "of 50")
json.dump({"torus": x5, "glue": g5}, open(f"{OUT}/halforbit.json", "w"))

# --- tori classes per N and how they were decided
tori = {}
for key, f in (("33_50", "logs/p2_kappa_tori.log"), ("33_56", "logs/p2_kappa_tori_33_56.log"),
               ("34_70", "logs/p2_kappa_tori_34_70.log")):
    rows = []
    for ln in open(f):
        m = re.match(r'N=(\d+): (\d+) classes; covered by a family or cylinder (\d+), decided by the '
                     r'cluster run (\d+), by KAPPA=\d+ or construction (\d+); open (\d+)', ln)
        if m:
            rows.append([int(v) for v in m.groups()])
    tori[key] = rows
json.dump(tori, open(f"{OUT}/tori.json", "w"))
print({k: (len(v), sum(r[1] for r in v)) for k, v in tori.items()})
