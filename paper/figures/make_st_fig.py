"""Figure for oscillators with a space-time period vector S = (s, k): a cross-section of
space-time along one spatial axis, with s = 1 and k = 2.  Cells congruent modulo S carry the same
letter; the window is k = 2 layers of 3 cells; the successor of a top-layer cell wraps around to
layer 0.  usage: python3 make_st_fig.py"""
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, FancyArrowPatch

BLUE, BLUEL, ORANGE, INK, INK2, GRIDC = "#2a78d6", "#dbe8f8", "#eb6834", "#26324a", "#52514e", "#cfcdc6"
plt.rcParams.update({"font.family": "serif", "font.size": 9, "mathtext.fontset": "cm",
                     "pdf.fonttype": 42})

s, k = 1, 2
I, T = range(-4, 5), range(-1, 4)
letters = {(-1, 0): "A", (0, 0): "B", (1, 0): "C", (-1, 1): "D", (0, 1): "E", (1, 1): "F"}


def label(i, t):
    m = t // k                                    # representative in layers 0..k-1
    return letters.get((i - m * s, t - m * k))


fig, ax = plt.subplots(figsize=(4.4, 2.5))
for i in I:
    for t in T:
        win = (i, t) in letters
        ax.add_patch(Rectangle((i, t), 1, 1, fc=BLUEL if win else "white",
                               ec=BLUE if win else GRIDC, lw=1.1 if win else 0.5, zorder=2 if win else 1))
        lab = label(i, t)
        if lab:
            ax.text(i + 0.5, t + 0.5, lab, ha="center", va="center", fontsize=8.5,
                    color=INK if win else INK2, alpha=1 if win else 0.75, zorder=3)
# the constraint at E = (0, 1): neighbours D, F in this section, successor one generation up
ax.add_patch(Rectangle((0, 1), 1, 1, fc="none", ec=ORANGE, lw=1.8, zorder=4))
ax.add_patch(Rectangle((0, 2), 1, 1, fc="none", ec=ORANGE, lw=1.8, ls=(0, (2, 1.4)), zorder=4))
ax.annotate("", xy=(0.5, 2.12), xytext=(0.5, 1.88),
            arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=1.1, mutation_scale=7), zorder=5)
arr = FancyArrowPatch((0.0, 2.55), (-1.0, 0.45), connectionstyle="arc3,rad=0.55",
                      arrowstyle="-|>", mutation_scale=8, color=INK2, lw=0.9, zorder=5)
ax.add_patch(arr)
ax.text(-1.95, 1.55, r"$-S$", fontsize=9, color=INK2, ha="center")
for t in T:
    ax.text(-4.35, t + 0.5, f"$t={t}$", ha="right", va="center", fontsize=8, color=INK2)
ax.text(0.5, -1.45, "space", ha="center", fontsize=8, color=INK2)
ax.set_xlim(-5.6, 5.2)
ax.set_ylim(-1.6, 4.15)
ax.set_aspect("equal")
ax.axis("off")
fig.tight_layout(pad=0.2)
fig.savefig("spacetime_window.pdf")
print("wrote spacetime_window.pdf")
