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
# 3x3 relaxation against the glue frequency relative to A1 (search/logs/p2_glue_tradeoff_A1.log):
# flat at 16/31 up to phi = 0.29 (the optimum needs no glue), down to 0.4888 for pure glue
rel = [(0, 16 / 31), (0.0958, 16 / 31), (0.2903, 16 / 31), (0.9030, 0.497128), (0.9681, 0.493421),
       (1.0, 0.488759)]
ax.plot(*zip(*rel), color=BLUE, lw=1.4, zorder=3)
ax.plot(*zip(*rel), "o", ms=3.2, color=BLUE, zorder=4)
ax.axhline(0.5, color=MUTED, lw=0.7, zorder=1)
for name, c in crys.items():
    phi, rho = crystal_point(c)
    ax.plot([0, phi], [0.5, rho], color=ORANGE, lw=0.7, alpha=0.4, zorder=2)
    ax.plot(phi, rho, "o", ms=4.2, color=ORANGE, mec="white", mew=0.6, zorder=5)
# labels: offsets for the isolated crystals, a leader line to a text column for the crowded middle
off = {"2,1": (5, 0, "left"), "3,1": (5, 0, "left"), "6,1": (5, 0, "left"), "7,3": (5, 0, "left"),
       "3,2": (5, -1, "left"), "4,1": (5, 0, "left")}
far = {"9,1": (0.30, 0.4995), "8,1": (0.62, 0.4975), "7,1": (0.18, 0.4935), "7,2": (0.18, 0.4890),
       "5,4": (0.18, 0.4845), "5,2": (0.62, 0.4930), "4,3": (0.38, 0.4800), "5,1": (0.62, 0.4885),
       "5,3": (0.62, 0.4848)}
for name, c in crys.items():
    phi, rho = crystal_point(c)
    if name in far:
        ax.annotate(f"({name})", (phi, rho), xytext=far[name], fontsize=6.4, color=INK2, ha="center",
                    va="center", arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.45, shrinkA=1, shrinkB=2))
        continue
    dx, dy, ha = off[name]
    ax.annotate(f"({name})", (phi, rho), xytext=(dx, dy), textcoords="offset points", fontsize=6.4,
                color=INK2, ha=ha, va="center")
ax.plot([0, 1], [0.5, 0.5 - 1 / 56], color=BLUE, lw=1.1, ls=(0, (4, 2)), zorder=3)
ax.annotate(r"all tori $\leq 50$ cells", (0.85, 0.5 - 0.85 / 56), xytext=(0.80, 0.4700),
            fontsize=7.2, color=INK, arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.6))
ax.text(0.33, 0.5195, r"$3\times3$ relaxation", fontsize=7.5, color=INK, ha="left")
ax.text(0.03, 0.4400, "glue crystals of the translation\n" r"families with $|a|+|b|\leq10$", fontsize=7.2,
        color=INK, ha="left", va="center")
ax.set_xlim(-0.02, 1.08)
ax.set_ylim(0.422, 0.523)
ax.set_xlabel(r"glue frequency $\varphi$ (relative to A1)")
ax.set_ylabel("density")
ax.set_title("(a)", loc="left", fontsize=8.5, fontweight="bold")
clean(ax)

# (b) the strip LP on 3 x k: without glue (A1) and in full; ranges where only bounds are known
ks = [3, 4, 5, 6, 7, 8]
free = [16 / 31, 88 / 171, 0.508251, 0.506494, 0.5, 0.5]
bx.plot(ks, free, "-o", color=AQUA, ms=3.6, lw=1.4, zorder=4, label="without glue (A1)")
full_exact = [(3, 16 / 31), (4, 88 / 171), (5, 0.509158)]
bx.plot(*zip(*full_exact), "-o", color=BLUE, ms=3.6, lw=1.4, zorder=4, label="full")
for k_, lo_, hi_ in ((6, 0.506623, 0.506704), (7, 45 / 89, 0.506704), (8, 45 / 89, 0.506704)):
    bx.plot([k_, k_], [lo_, hi_], color=BLUE, lw=2.2, solid_capstyle="butt", zorder=3)
bx.plot([5, 6], [0.509158, 0.506623], color=BLUE, lw=1.0, ls=(0, (2, 2)), zorder=3)
bx.text(7.15, 45 / 89 - 0.0004, r"$\geq 45/89$", fontsize=7, color=INK2, va="top")
bx.axhline(0.5, color=MUTED, lw=0.7, zorder=1)
bx.set_xticks(ks)
bx.set_xticklabels([f"$3\\times{k_}$" for k_ in ks], fontsize=7)
bx.set_ylim(0.4985, 0.5175)
bx.set_xlim(2.6, 8.6)
bx.set_ylabel("LP value")
bx.set_title("(b)", loc="left", fontsize=8.5, fontweight="bold")
bx.legend(fontsize=7, frameon=False, loc="upper right")
clean(bx)
handles = [Line2D([], [], color=BLUE, lw=1.6), Line2D([], [], color=INK2, lw=1.2, ls=(0, (4, 2))),
           Line2D([], [], color=ORANGE, marker="o", ls="none", ms=4.5, mec="white")]
fig.legend(handles, [r"$3\times3$ relaxation", "all small tori", "family glue crystal"],
           loc="lower left", ncol=3, fontsize=7, frameon=False, handlelength=2.2, columnspacing=1.3,
           bbox_to_anchor=(0.04, 0.0))
fig.tight_layout(pad=0.3, w_pad=1.4, rect=(0, 0.07, 1, 1))
fig.savefig("tradeoff.pdf")
plt.close(fig)
print("wrote tradeoff.pdf")

# ------------------------------------------------------------------ kappa*
# 1/kappa* relative to A1 (search/logs/p2_kappa_family_cert_A1_full*.log) and, grey, relative to the
# list of 1191 windows; vertical periods relative to A1 (search/logs/p2_vperiod_A1.log)
fams = [(3, [("2,1", 10, 14)]), (4, [("3,1", 50, 50)]), (5, [("3,2", 22, 26), ("4,1", 44, 48)]),
        (6, [("5,1", 36, 42)]), (7, [("5,2", 38, 56), ("4,3", 34, 42), ("6,1", 26, 26)]),
        (8, [("7,1", 38, 38), ("5,3", 36, 42)]), (9, [("8,1", 58, 58), ("7,2", 32, 40), ("5,4", 34, 38)]),
        (10, [("9,1", 56, 68), ("7,3", 42, 56)])]
vper = [(4, 24), (5, 40), (6, 42), (7, 32)]
fig, ax = plt.subplots(figsize=(6.6, 2.95))
xs, labels, groups = [], [], []
k = 0
for r, fs in fams:
    k0 = k
    for name, q, q_old in fs:
        ax.bar(k, q, width=0.62, color=BLUE, zorder=3)
        if q_old != q:
            ax.plot([k - 0.31, k + 0.31], [q_old, q_old], color=MUTED, lw=1.4, zorder=4)
        ax.text(k, q - 1.2, str(q), ha="center", va="top", fontsize=6.4, color="white", zorder=5)
        labels.append(f"({name})")
        xs.append(k)
        k += 1
    groups.append((r, (k0 + k - 1) / 2))
    k += 0.25
fam_mid = (xs[0] + xs[-1]) / 2
k += 0.5
c0 = k
for w, q in vper:
    ax.bar(k, q, width=0.62, color=BLUE, zorder=3, hatch="////", edgecolor="white", lw=0)
    ax.text(k, q + 1.2, str(q), ha="center", fontsize=6.4, color=INK2)
    labels.append(f"$p={w}$")
    xs.append(k)
    k += 1
c33_mid = (c0 + k - 1) / 2
for y, dy, lab, col in ((50, -2, r"tori $\leq40$ cells", BLUE), (56, 2, r"tori $\leq50$ cells", BLUE)):
    ax.plot([-0.6, k - 0.45], [y, y], color=col, lw=0.9, ls=(0, (4, 2)), zorder=2)
    ax.text(k - 0.3, y + dy, lab, fontsize=6.6, color=INK2, ha="left", va="center")
ax.set_xticks(xs)
ax.set_xticklabels(labels, fontsize=6.4, rotation=90)
ax.set_xlim(-0.6, k + 2.0)
ax.set_ylim(0, 75)
ax.set_ylabel(r"$1/\kappa^\ast$")
gi = 0
for r, fs in fams:
    x0, x1 = xs[gi], xs[gi + len(fs) - 1]
    gi += len(fs)
    ax.plot([x0 - 0.35, x1 + 0.35], [-16.5, -16.5], color=MUTED, lw=0.7, clip_on=False)
    ax.text((x0 + x1) / 2, -20.5, f"{r}", ha="center", va="center", fontsize=6.8, color=INK2)
ax.text(fam_mid, -28.5, r"families $(a,b)$ by $|a|+|b|$", ha="center", fontsize=7.4, color=INK)
ax.text(c33_mid, -28.5, "vertical\nperiods", ha="center", fontsize=7.4, color=INK, linespacing=1.0)
ax.legend([Line2D([], [], color=BLUE, lw=5), Line2D([], [], color=MUTED, lw=1.4)],
          ["relative to A1", r"relative to the list of $1\,191$"], fontsize=6.6, frameon=False,
          loc="upper left", ncol=2)
clean(ax)
ax.grid(False, axis="x")
fig.tight_layout(pad=0.3)
fig.subplots_adjust(bottom=0.36)
fig.savefig("kappa.pdf")
plt.close(fig)
print("wrote kappa.pdf")

# ------------------------------------------------------------------ tori
tori = json.load(open("tori.json"))
fig, ax = plt.subplots(figsize=(6.6, 1.9))
rows = [r for r in tori["33_56"] if r[0] <= 50]
r50 = {r[0]: r for r in tori["33_50"]}                 # N <= 40: the K = 50 run
rows = [r50[r[0]] if r[0] <= 40 else r for r in rows]
N = [r[0] for r in rows]
cov = [r[2] for r in rows]
sat = [r[3] + r[4] for r in rows]
assert not any(r[5] for r in rows)
ax.bar(N, cov, width=0.78, color=BLUE, zorder=3, label="covered by a family or cylinder")
ax.bar(N, sat, bottom=cov, width=0.78, color=ORANGE, zorder=3, label="decided by SAT (or by construction)")
ax.set_title(r"$\kappa=1/50$ ($N\leq40$) and $1/56$ ($N\leq50$)", loc="left", fontsize=8)
ax.set_ylabel("classes")
ax.set_xlabel(r"number of cells $N$")
ax.set_xlim(0.3, 50.7)
clean(ax)
ax.grid(False, axis="x")
ax.legend(fontsize=7, frameon=False, loc="upper left")
fig.tight_layout(pad=0.3)
fig.savefig("tori.pdf")
plt.close(fig)
print("wrote tori.pdf")
