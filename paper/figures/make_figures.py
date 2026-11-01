"""Figures for the paper.  Data are copied from the logs under ../../search (see the paper's
tables for the same numbers).  usage: python3 make_figures.py"""
import math
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

BLUE, ORANGE = "#2a78d6", "#eb6834"
INK, INK2, GRID = "#0b0b0b", "#52514e", "#e4e3df"

plt.rcParams.update({
    "font.family": "serif", "font.size": 8.5, "axes.labelsize": 8.5,
    "axes.edgecolor": INK2, "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
    "axes.linewidth": 0.6, "xtick.major.width": 0.6, "ytick.major.width": 0.6,
    "legend.frameon": False, "pdf.fonttype": 42, "mathtext.fontset": "cm",
})


def style(ax):
    ax.grid(True, color=GRID, lw=0.5, zorder=0)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)


# ---------------------------------------------------------------- LP excess over 1/2
# period-2 average LP on k x l pair windows: cells per layer -> value (exact or upper bound)
p2 = [(9, 16 / 31, "3x3", True), (12, 88 / 171, "4x3", True),
      (16, 0.510391, "4x4", False), (20, 0.507397, "5x4", False)]
# general space-time a x b x 2 LP: cells per layer -> (lower, upper, exact?)
# 4x3x2 is exactly 88/171: at least the period-2 value, at most the 21-cell sub-window value
st = [(9, 16 / 31, 16 / 31, "3x3x2", True), (12, 88 / 171, 88 / 171, "4x3x2", True)]
ST442 = (0.510392, 0.510392)   # 4x4x2: upper bound only (search/ext/st_442.log)
if ST442:
    st.append((16, ST442[0], ST442[1], "4x4x2", False))

fig, ax = plt.subplots(figsize=(3.4, 2.5))
style(ax)
xs = [c for c, *_ in p2]
ys = [v - 0.5 for _, v, _, _ in p2]
ax.plot(xs, ys, color=BLUE, lw=1.2, zorder=3)
for c, v, lab, exact in p2:
    ax.plot([c], [v - 0.5], marker="o", ms=5.5, mfc=BLUE if exact else "white", mec=BLUE,
            mew=1.2, zorder=4, ls="none")
    ax.annotate(lab.replace("x", "×"), (c, v - 0.5), textcoords="offset points",
                xytext=(5, 4), fontsize=7, color=INK2)
for c, lo, hi, lab, exact in st:
    ax.plot([c + 0.35], [hi - 0.5], marker="s", ms=4.5, mfc=ORANGE if exact else "white",
            mec=ORANGE, mew=1.2, zorder=4, ls="none")
    if hi - lo > 1e-9:
        ax.plot([c + 0.35] * 2, [lo - 0.5, hi - 0.5], color=ORANGE, lw=1.0, zorder=3)
# least-squares geometric trend through the period-2 points
n = len(xs)
lx = [math.log(y) for y in ys]
mx, my = sum(xs) / n, sum(lx) / n
slope = sum((x - mx) * (l - my) for x, l in zip(xs, lx)) / sum((x - mx) ** 2 for x in xs)
icpt = my - slope * mx
tx = [8, 30]
ax.plot(tx, [math.exp(icpt + slope * t) for t in tx], color=INK2, lw=0.7, ls=(0, (3, 3)),
        zorder=2)
ax.text(21.0, math.exp(icpt + slope * 21.0) * 0.70,
        f"log-linear fit:\n\u00d7{math.exp(slope):.3f} per cell", fontsize=6.8, color=INK2)
ax.set_yscale("log")
ax.set_xlim(7.5, 30.5)
ax.set_ylim(3e-3, 2.5e-2)
ax.set_xlabel("cells per time layer of the window")
ax.set_ylabel("LP value − 1/2")
from matplotlib.lines import Line2D
h = [Line2D([], [], color=BLUE, marker="o", ms=5, mfc=BLUE, lw=1.2,
            label="period-2 average LP"),
     Line2D([], [], color=ORANGE, marker="s", ms=4.5, mfc=ORANGE, lw=0,
            label="general space-time LP ($a\\times b\\times 2$)"),
     Line2D([], [], color=INK2, marker="o", ms=5, mfc="white", lw=0,
            label="open marker: upper bound only")]
ax.legend(handles=h, loc="lower left", fontsize=6.8, handlelength=1.6)
fig.tight_layout(pad=0.3)
fig.savefig("lp_trend.pdf")
print(f"trend factor per cell {math.exp(slope):.4f}")

# ---------------------------------------------------------------- torus maxima
# maximal average density over all cycles on all lattices of index N (search/torus logs)
tor = {1: 0, 2: .5, 3: 0, 4: .5, 5: .4, 6: .5, 7: .428571, 8: .5, 9: .444444, 10: .5,
       11: .454545, 12: .5, 13: .461538, 14: .5, 15: .466667, 16: .5, 17: .470588, 18: .5,
       19: .473684, 20: .5, 21: .476190, 22: .5, 23: .478261, 24: .5, 25: .5, 26: .5,
       27: .481481, 28: .5, 29: .482759, 30: .5, 31: .483871, 32: .5}
fig, ax = plt.subplots(figsize=(3.4, 2.3))
style(ax)
ax.axhline(0.5, color=INK2, lw=0.7, zorder=2)
cx = [k / 10 for k in range(10, 330)]
ax.plot(cx, [(x - 1) / (2 * x) for x in cx], color=INK2, lw=0.7, ls=(0, (3, 3)), zorder=2)
ev = sorted(k for k in tor if k % 2 == 0)
od = sorted(k for k in tor if k % 2 == 1)
ax.plot(ev, [tor[k] for k in ev], "o", ms=4.5, color=BLUE, zorder=4, label="$N$ even")
ax.plot(od, [tor[k] for k in od], "s", ms=4.2, mfc="white", mec=ORANGE, mew=1.1, zorder=4,
        label="$N$ odd")
ax.annotate("$N=25$", (25, 0.5), textcoords="offset points", xytext=(-8, -13), fontsize=7,
            color=INK2)
ax.text(33.0, 0.503, "1/2", va="bottom", ha="center", fontsize=7, color=INK2)
ax.text(17.5, 0.452, "$(N-1)/2N$", fontsize=7, color=INK2)
ax.set_xlim(0, 34.5)
ax.set_ylim(0.37, 0.52)
ax.set_xlabel("lattice index $N$")
ax.set_ylabel("max. average density")
ax.legend(loc="lower right", fontsize=7, handletextpad=0.3)
fig.tight_layout(pad=0.3)
fig.savefig("torus_max.pdf")
