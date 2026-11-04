"""Charts of dangerous_configurations.tex:
  tradeoff.pdf  density against glue frequency: the window relaxations above 1/2, real configurations
                below (family glue crystals, torus bounds);
  kappa.pdf     1/kappa* (glue windows that one missing live cell-phase can pay for) per family and
                cylinder, with the torus bounds;
  tori.pdf      classes of twisted tori per number of cells N and how each class was decided.
Numbers: ROADMAP.md (glue entries), search/logs/p2_kappa_family_cert*.log, crystals.json, tori.json.
usage: python3 make_charts.py"""
import json
from fractions import Fraction as F

import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt  # noqa: E402

INK, INK2, MUTED, GRID = "#0b0b0b", "#52514e", "#8a8984", "#e4e2dc"
BLUE, ORANGE, AQUA = "#2a78d6", "#eb6834", "#1baf7a"
plt.rcParams.update({"font.family": "serif", "font.size": 8.5, "mathtext.fontset": "cm",
                     "pdf.fonttype": 42, "axes.edgecolor": MUTED, "axes.labelcolor": INK,
                     "xtick.color": INK2, "ytick.color": INK2, "axes.linewidth": 0.6,
                     "xtick.major.width": 0.6, "ytick.major.width": 0.6})


def clean(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    ax.grid(True, color=GRID, lw=0.5, zorder=0)
    ax.set_axisbelow(True)


crys = json.load(open("crystals.json"))


def crystal_point(c):
    L = len(c["w0"])
    live = c["w0"].count("1") + c["w1"].count("1")
    glue = sum(int(v) for v in c["glue"])
    return glue / (2 * L), live / (2 * L)


# ------------------------------------------------------------------ trade-off
from matplotlib.lines import Line2D  # noqa: E402
fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.6, 3.0), gridspec_kw={"width_ratios": [1.35, 1]})
# 3x3 relaxation: upper envelope at sampled glue frequencies (allowed set of the tori <= 32 cells)
rel = [(0, 0.5), (2 / 39, 20 / 39), (0.13, 16 / 31), (0.18, 16 / 31), (0.77, 0.5084), (0.92, 0.5014),
       (1.0, 0.4906)]
ax.plot(*zip(*rel), color=BLUE, lw=1.4, zorder=3)
ax.plot(*zip(*rel), "o", ms=3.2, color=BLUE, zorder=4)
ax.axhline(0.5, color=MUTED, lw=0.7, zorder=1)
for name, c in crys.items():
    phi, rho = crystal_point(c)
    ax.plot([0, phi], [0.5, rho], color=ORANGE, lw=0.7, alpha=0.4, zorder=2)
    ax.plot(phi, rho, "o", ms=4.2, color=ORANGE, mec="white", mew=0.6, zorder=5)
off = {"2,1": (-6, 0, "right"), "3,1": (6, -3, "left"), "6,1": (6, 0, "left"), "3,2": (-4, -8, "right"),
       "4,1": (2, -9, "center"), "5,1": (-4, -7, "right"), "5,2": (3, 8, "center")}
# the crowded middle: labels placed in data coordinates with leader lines
far = {"9,1": (0.55, 0.5022), "7,3": (0.76, 0.4930), "7,1": (0.25, 0.4842), "7,2": (0.37, 0.4790), "8,1": (0.45, 0.4985), "4,3": (0.60, 0.4960),
       "5,4": (0.55, 0.4770), "5,3": (0.68, 0.4915)}
for name, c in crys.items():
    phi, rho = crystal_point(c)
    if name in far:
        ax.annotate(f"({name})", (phi, rho), xytext=far[name], fontsize=6.8, color=INK2, ha="center",
                    va="center", arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.5, shrinkA=1, shrinkB=2))
        continue
    dx, dy, ha = off[name]
    ax.annotate(f"({name})", (phi, rho), xytext=(dx, dy), textcoords="offset points", fontsize=6.8,
                color=INK2, ha=ha, va="center")
ax.plot([0, 1], [0.5, 0.5 - 1 / 56], color=BLUE, lw=1.1, ls=(0, (4, 2)), zorder=3)
ax.annotate(r"all tori $\leq 50$ cells", (0.16, 0.5 - 0.16 / 56), xytext=(0.03, 0.4720),
            fontsize=7.2, color=INK, arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.6))
ax.text(0.30, 0.5175, r"$3\times3$ relaxation", fontsize=7.5, color=INK, ha="left")
ax.text(0.30, 0.4430, "glue crystals of the translation\n" r"families with $|a|+|b|\leq10$", fontsize=7.2,
        color=INK, ha="left", va="center")
ax.set_xlim(-0.02, 1.08)
ax.set_ylim(0.422, 0.523)
ax.set_xlabel(r"glue frequency $\varphi$")
ax.set_ylabel("density")
ax.set_title("(a)", loc="left", fontsize=8.5, fontweight="bold")
clean(ax)

# (b) near phi = 0: the slopes; colour = window, solid = relaxation, dashed = all tori
lines = [(BLUE, 0.25, 2 / 39, "+1/4", "-", (0.012, 0.5072)),
         (AQUA, 3 / 40, 20 / 113, "+3/40", "-", (0.118, 0.5062)),
         (BLUE, -1 / 56, 0.2, "\u22121/56", (0, (4, 2)), (0.150, 0.4962)),
         (AQUA, -1 / 70, 0.2, "\u22121/70", (0, (4, 2)), (0.150, 0.4988))]
for col, sl, xe, lab, ls, (tx, ty) in lines:
    bx.plot([0, xe], [0.5, 0.5 + sl * xe], color=col, lw=1.4, ls=ls, zorder=3)
    bx.text(tx, ty, lab, fontsize=7.2, color=INK, ha="left", va="center")
bx.plot(2 / 39, 20 / 39, "o", ms=4, color=BLUE, zorder=4)
bx.annotate("20/39", (2 / 39, 20 / 39), xytext=(5, 0), textcoords="offset points", fontsize=7, color=INK2,
            va="center")
bx.plot(20 / 113, 58 / 113, "o", ms=4, color=AQUA, zorder=4)
bx.annotate("58/113", (20 / 113, 58 / 113), xytext=(-3, 7), textcoords="offset points", fontsize=7,
            color=INK2, ha="center")
bx.axhline(0.5, color=MUTED, lw=0.7, zorder=1)
bx.set_xlim(0, 0.2)
bx.set_ylim(0.4925, 0.5165)
bx.set_xlabel(r"glue frequency $\varphi$")
bx.set_title("(b)", loc="left", fontsize=8.5, fontweight="bold")
clean(bx)
handles = [Line2D([], [], color=BLUE, lw=1.6), Line2D([], [], color=AQUA, lw=1.6),
           Line2D([], [], color=INK2, lw=1.2), Line2D([], [], color=INK2, lw=1.2, ls=(0, (4, 2))),
           Line2D([], [], color=ORANGE, marker="o", ls="none", ms=4.5, mec="white")]
fig.legend(handles, [r"$3\times3$ window", r"$3\times4$ window", "relaxation",
                     "all small tori", "family glue crystal"],
           loc="lower center", ncol=5, fontsize=7, frameon=False, handlelength=2.2, columnspacing=1.3)
fig.tight_layout(pad=0.3, w_pad=1.4, rect=(0, 0.07, 1, 1))
fig.savefig("tradeoff.pdf")
plt.close(fig)
print("wrote tradeoff.pdf")

# ------------------------------------------------------------------ kappa*
fams = [(3, [("2,1", 14)]), (4, [("3,1", 50)]), (5, [("3,2", 26), ("4,1", 48)]), (6, [("5,1", 42)]),
        (7, [("5,2", 56), ("4,3", 42), ("6,1", 26)]), (8, [("7,1", 38), ("5,3", 42)]),
        (9, [("8,1", 58), ("7,2", 40), ("5,4", 38)]), (10, [("9,1", 68), ("7,3", 56)])]
cyl33 = [(4, 24), (5, 44), (6, 42)]
cyl34 = [("4", 28, 24), ("5", 60, 70), ("6", 44, 48)]
fig, ax = plt.subplots(figsize=(6.6, 2.95))
xs, labels, groups = [], [], []
k = 0
for r, fs in fams:
    k0 = k
    for name, q in fs:
        ax.bar(k, q, width=0.62, color=BLUE, zorder=3)
        ax.text(k, q + 1.2, str(q), ha="center", fontsize=6.6, color=INK2)
        labels.append(f"({name})")
        xs.append(k)
        k += 1
    groups.append((r, (k0 + k - 1) / 2))
    k += 0.25
fam_mid = (xs[0] + xs[-1]) / 2
k += 0.5
c0 = k
for w, q in cyl33:
    ax.bar(k, q, width=0.62, color=BLUE, zorder=3, hatch="////", edgecolor="white", lw=0)
    ax.text(k, q + 1.2, str(q), ha="center", fontsize=6.6, color=INK2)
    labels.append(f"$w={w}$")
    xs.append(k)
    k += 1
c33_mid = (c0 + k - 1) / 2
k += 0.6
c0 = k
for w, q1, q2 in cyl34:
    ax.bar(k - 0.17, q1, width=0.32, color=AQUA, zorder=3, hatch="////", edgecolor="white", lw=0)
    ax.bar(k + 0.17, q2, width=0.32, color=AQUA, zorder=3, hatch="////", edgecolor="white", lw=0)
    ax.text(k - 0.17, q1 + 1.2, str(q1), ha="center", fontsize=6.0, color=INK2)
    ax.text(k + 0.17, q2 + 1.2, str(q2), ha="center", fontsize=6.0, color=INK2)
    labels.append(f"$w={w}$")
    xs.append(k)
    k += 1
c34_mid = (c0 + k - 1) / 2
for y, dy, lab, col in ((50, -2, r"$3\times3$ tori $\leq40$ cells", BLUE),
                        (56, 2, r"$3\times3$ tori $\leq50$ cells", BLUE), (70, 0, r"$3\times4$ tori $\leq40$ cells", AQUA)):
    ax.plot([-0.6, k - 0.45], [y, y], color=col, lw=0.9, ls=(0, (4, 2)), zorder=2)
    ax.text(k - 0.3, y + dy, lab, fontsize=6.6, color=INK2, ha="left", va="center")
ax.set_xticks(xs)
ax.set_xticklabels(labels, fontsize=6.4, rotation=90)
ax.set_xlim(-0.6, k + 2.6)
ax.set_ylim(0, 80)
ax.set_ylabel(r"$1/\kappa^\ast$")
gi = 0
for r, fs in fams:
    x0, x1 = xs[gi], xs[gi + len(fs) - 1]
    gi += len(fs)
    ax.plot([x0 - 0.35, x1 + 0.35], [-17.5, -17.5], color=MUTED, lw=0.7, clip_on=False)
    ax.text((x0 + x1) / 2, -21.5, f"{r}", ha="center", va="center", fontsize=6.8, color=INK2)
ax.text(fam_mid, -30, r"$3\times3$, families $(a,b)$ by $|a|+|b|$", ha="center", fontsize=7.4, color=INK)
ax.text(c33_mid, -30, "$3\\times3$\ncylinders", ha="center", fontsize=7.4, color=INK, linespacing=1.0)
ax.text(c34_mid, -30, "$3\\times4$\ncylinders", ha="center", fontsize=7.4, color=INK, linespacing=1.0)
clean(ax)
ax.grid(False, axis="x")
fig.tight_layout(pad=0.3)
fig.subplots_adjust(bottom=0.36)
fig.savefig("kappa.pdf")
plt.close(fig)
print("wrote kappa.pdf")

# ------------------------------------------------------------------ tori
tori = json.load(open("tori.json"))
fig, axs = plt.subplots(2, 1, figsize=(6.6, 3.3), sharex=True)
for ax, key, title, nmax in ((axs[0], "33_56", r"$3\times3$ windows, $\kappa=1/50$ ($N\leq40$) and $1/56$ ($N\leq50$)", 50),
                             (axs[1], "34_70", r"$3\times4$ windows, $\kappa=1/70$", 40)):
    rows = [r for r in tori[key] if r[0] <= nmax]
    if key == "33_56":   # N <= 40: the K = 50 run (cluster run + KAPPA questions)
        r50 = {r[0]: r for r in tori["33_50"]}
        rows = [r50[r[0]] if r[0] <= 40 else r for r in rows]
    N = [r[0] for r in rows]
    cov = [r[2] for r in rows]
    sat = [r[3] + r[4] for r in rows]
    opn = [r[5] for r in rows]
    assert not any(opn)
    ax.bar(N, cov, width=0.78, color=BLUE, zorder=3, label="covered by a family or cylinder")
    ax.bar(N, sat, bottom=cov, width=0.78, color=ORANGE, zorder=3, label="decided by SAT (or by construction)")
    ax.set_title(title, loc="left", fontsize=8)
    ax.set_ylabel("classes")
    clean(ax)
    ax.grid(False, axis="x")
axs[0].legend(fontsize=7, frameon=False, loc="upper left")
axs[1].set_xlabel(r"number of cells $N$")
axs[1].set_xlim(0.3, 50.7)
fig.tight_layout(pad=0.3, h_pad=0.6)
fig.savefig("tori.pdf")
plt.close(fig)
print("wrote tori.pdf")
