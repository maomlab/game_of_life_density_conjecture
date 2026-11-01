"""A wall of tight patterns of the period-2 certificate on the 3 x 3 block (value 16/31): a strip
of height 5, periodic with period 6 along the strip, every 3 x 3 window of which (in both phases)
is a tight pattern (search/tight_tiling.py; one of the 18 such walls).  The second phase is the
first reflected top to bottom.  usage: python3 make_wall_fig.py"""
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

LIVE, DEAD, GRIDC, INK2 = "#26324a", "#fbfaf7", "#cfcdc6", "#52514e"
plt.rcParams.update({"font.family": "serif", "font.size": 9, "mathtext.fontset": "cm",
                     "pdf.fonttype": 42})

PHASE0 = ["..####", "...##.", "#.##.#", "##....", "###..#"]
PHASE1 = PHASE0[::-1]
REPS = 3

fig, axs = plt.subplots(1, 2, figsize=(5.6, 1.5))
for ax, rows, lab in zip(axs, (PHASE0, PHASE1), ("phase $x$", "phase $F(x)$")):
    H, Wd = len(rows), len(rows[0]) * REPS
    for r, row in enumerate(rows):
        for c in range(Wd):
            live = row[c % len(row)] == "#"
            ax.add_patch(Rectangle((c, H - 1 - r), 1, 1, fc=LIVE if live else DEAD, ec=GRIDC, lw=0.4))
    ax.set_xlim(-0.2, Wd + 0.2)
    ax.set_ylim(-0.2, H + 0.2)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(lab, fontsize=8.5, color=INK2, pad=3)
fig.tight_layout(pad=0.2, w_pad=1.2)
fig.savefig("wall.pdf")
print("wrote wall.pdf")
