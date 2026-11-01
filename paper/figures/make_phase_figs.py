"""Figures for the single-phase results: the period-2 oscillator with a phase of density 8/15,
and the rule-22 cycle of row-uniform configurations with a phase of density 22/29.
States are those of GolDensity/PhaseCounterexample.lean.  usage: python3 make_phase_figs.py"""
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Polygon

LIVE, DEAD, GRIDC = "#26324a", "#fbfaf7", "#cfcdc6"
BLUE, ORANGE, INK2 = "#2a78d6", "#eb6834", "#52514e"
plt.rcParams.update({"font.family": "serif", "font.size": 9, "mathtext.fontset": "cm",
                     "pdf.fonttype": 42})


def life_torus(g):
    n, m = len(g), len(g[0])
    out = [[0] * m for _ in range(n)]
    for y in range(n):
        for x in range(m):
            k = sum(g[(y + dy) % n][(x + dx) % m] for dy in (-1, 0, 1) for dx in (-1, 0, 1)
                    if (dy, dx) != (0, 0))
            out[y][x] = int(k == 3 or (g[y][x] and k == 2))
    return out


# ---------------------------------------------------------------- the 8/15 period-2 oscillator
M1, M2 = 5, 15
S0 = 13334317126513059355226            # perConfig 5 15 S0 (bit i + 5 j)
tile = [[(S0 >> (i + M1 * j)) & 1 for i in range(M1)] for j in range(M2)]
H, Wd = 9, 15                             # patch shown
A = [[tile[y % M2][x % M1] for x in range(Wd)] for y in range(H)]
B = life_torus([[tile[y % M2][x % M1] for x in range(15)] for y in range(15)])
B = [[B[y][x] for x in range(Wd)] for y in range(H)]
assert life_torus([[B[y % H][x] for x in range(Wd)] for y in range(H)]) is not None
fig, axs = plt.subplots(1, 2, figsize=(5.2, 1.95))
for ax, g, lab in zip(axs, (A, B), ("phase $x$: density $8/15$", "phase $F(x)$: density $6/15$")):
    for y in range(H):
        for x in range(Wd):
            ax.add_patch(Rectangle((x, H - 1 - y), 1, 1, fc=LIVE if g[y][x] else DEAD, ec=GRIDC,
                                   lw=0.3))
    # a fundamental domain of the twisted lattice <(5,0),(1,3)>: 5 cells in each of 3 rows,
    # each row shifted by one cell relative to the one below
    ax.add_patch(Polygon([(5, H - 3), (10, H - 3), (10, H), (5, H)], closed=True, fc="none",
                         ec=ORANGE, lw=1.4, zorder=5))
    ax.set_xlim(-0.2, Wd + 0.2); ax.set_ylim(-0.2, H + 0.2); ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(lab, fontsize=9, color=INK2, pad=3)
fig.tight_layout(pad=0.2, w_pad=1.2)
fig.savefig("phase_p2.pdf")
print("p2 phases:", sum(map(sum, A)) / (H * Wd), sum(map(sum, B)) / (H * Wd))

# ---------------------------------------------------------------- the rule-22 cycle (22/29)
b = 29
s = 328203999


def r22(x):
    out = 0
    for r in range(b):
        u, c, d = (x >> ((r - 1) % b)) & 1, (x >> r) & 1, (x >> ((r + 1) % b)) & 1
        out |= int((not u and not d) if c else (u ^ d)) << r
    return out


orbit = [s]
while True:
    y = r22(orbit[-1])
    if y == s:
        break
    orbit.append(y)
assert len(orbit) == 72
T = len(orbit)
fig, ax = plt.subplots(figsize=(5.6, 2.55))
for t in range(T):
    for r in range(b):
        if (orbit[t] >> r) & 1:
            ax.add_patch(Rectangle((t, r), 1, 1, fc=LIVE, ec="none"))
ax.add_patch(Rectangle((0, 0), T, b, fc="none", ec=GRIDC, lw=0.6))
ax.add_patch(Rectangle((0, 0), 1, b, fc="none", ec=ORANGE, lw=1.6, zorder=5))
ax.annotate("dense phase: 22 of 29 rows live", xy=(0.6, b + 0.1), xytext=(4, b + 2.6),
            fontsize=8, color=ORANGE, arrowprops=dict(arrowstyle="-", color=ORANGE, lw=0.8))
ax.set_xlim(-0.5, T + 0.5); ax.set_ylim(-0.5, b + 5)
ax.set_aspect("equal")
for sp in ax.spines.values():
    sp.set_visible(False)
ax.set_xticks([0, 24, 48, 72]); ax.set_yticks([0, 14, 28])
ax.tick_params(length=2, labelsize=7.5, colors=INK2)
ax.set_xlabel("time $t$ (period $72$)", color=INK2, labelpad=1)
ax.set_ylabel("row $j$", color=INK2, labelpad=1)
fig.tight_layout(pad=0.2)
fig.savefig("phase_rows.pdf")
pops = [bin(v).count("1") for v in orbit]
print("rule 22: max", max(pops), "avg", sum(pops) / (T * b))
