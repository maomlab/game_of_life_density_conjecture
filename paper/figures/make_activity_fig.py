"""Density versus activity for every Life cycle on every torus with at most 22 cells
(search/torus/act_1_22.log, from cycles.c with DUMP_ACT=1), against the proved bounds
density <= 1/2 + activity/20 (Activity.lean) and density <= 0.51123 (BoundG2.lean).
usage: python3 make_activity_fig.py"""
import re
from fractions import Fraction as F
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

BLUE, ORANGE, INK2, GRID = "#2a78d6", "#eb6834", "#52514e", "#e4e3df"
plt.rcParams.update({"font.family": "serif", "font.size": 8.5, "mathtext.fontset": "cm",
                     "pdf.fonttype": 42, "axes.edgecolor": INK2, "axes.linewidth": 0.6,
                     "xtick.color": INK2, "ytick.color": INK2})

pts = set()
for line in open("../../search/torus/act_1_22.log"):
    m = re.match(r"ACT N=(\d+) p=(\d+) pop=(\d+) flips=(\d+)", line)
    if m:
        N, p, pop, fl = map(int, m.groups())
        pts.add((F(fl, p * N), F(pop, p * N)))
xs = [float(a) for a, d in pts]
ys = [float(d) for a, d in pts]
print(len(pts), "distinct (activity, density) points; max density", max(ys))

fig, ax = plt.subplots(figsize=(4.6, 2.9))
ax.grid(True, color=GRID, lw=0.5, zorder=0)
for sp in ("top", "right"):
    ax.spines[sp].set_visible(False)
ax.scatter(xs, ys, s=7, color=BLUE, alpha=0.55, lw=0, zorder=3, label="Life cycles on tori, $N\\leq22$")
X = [0, 1]
ax.plot(X, [0.5 + x / 20 for x in X], color=ORANGE, lw=1.4, zorder=4,
        label="proved: density $\\leq \\frac{1}{2} +\\frac{1}{20}\\,$activity")
ax.axhline(0.51123, color=ORANGE, lw=1.0, ls=(0, (4, 2)), zorder=4,
           label="proved: density $\\leq 0.51123$")
ax.axhline(0.5, color=INK2, lw=0.7, ls=(0, (1, 2)), zorder=2)
ax.text(0.985, 0.497, "1/2", ha="right", va="top", fontsize=7.5, color=INK2)
ax.set_xlim(-0.01, 1.01)
ax.set_ylim(0.25, 0.56)
ax.set_xlabel("activity (fraction of cell-steps that change state)")
ax.set_ylabel("average density")
ax.legend(loc="lower right", fontsize=7, frameon=True, facecolor="white", edgecolor="none", framealpha=0.92)
fig.tight_layout(pad=0.3)
fig.savefig("activity.pdf")
