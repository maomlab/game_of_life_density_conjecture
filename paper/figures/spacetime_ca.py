"""Space-time diagram of a periodic orbit of the one-dimensional cellular automaton rule 73
(panel a of the space-time lift figure).  Also writes ca_orbit.json, which tube_blender.py
wraps around a tube (panel b).  usage: python3 spacetime_ca.py"""
import json
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

RULE, L = 73, 20
# one configuration of a period-15 orbit on the ring Z/20 (found by random search)
X0 = [int(c) for c in "00000110000001100000"]
SHIFT = 15          # rotate so that the wide pocket is drawn in one piece


def step(x):
    n = len(x)
    return [(RULE >> (4 * x[(i - 1) % n] + 2 * x[i] + x[(i + 1) % n])) & 1 for i in range(n)]


orbit = [X0]
while True:
    nxt = step(orbit[-1])
    if nxt == X0:
        break
    orbit.append(nxt)
P = len(orbit)
assert P == 15
orbit = [r[SHIFT:] + r[:SHIFT] for r in orbit]
density = sum(map(sum, orbit)) / (P * L)
json.dump({"rule": RULE, "period": P, "width": L, "rows": orbit}, open("ca_orbit.json", "w"))
print(f"rule {RULE}: period {P}, spatial period {L}, density {density:.4f}")

LIVE, DEAD, GRIDC = "#26324a", "#fbfaf7", "#cfcdc6"
BLUE, ORANGE, INK2 = "#2a78d6", "#eb6834", "#52514e"
plt.rcParams.update({"font.family": "serif", "font.size": 9, "mathtext.fontset": "cm",
                     "pdf.fonttype": 42})

W, T = 2 * L, 2 * P                      # two spatial periods, two temporal periods
fig, ax = plt.subplots(figsize=(3.0, 2.12))
for t in range(T):
    for i in range(W):
        live = orbit[t % P][i % L]
        ax.add_patch(Rectangle((i, t), 1, 1, fc=LIVE if live else DEAD, ec=GRIDC, lw=0.25))
# one temporal period, glued along its top and bottom edges
for y in (0, P, 2 * P):
    ax.plot([0, W], [y, y], color=ORANGE, lw=1.4, solid_capstyle="butt", zorder=5)
ax.annotate("", xy=(W + 0.8, P), xytext=(W + 0.8, 0),
            arrowprops=dict(arrowstyle="<->", color=INK2, lw=0.7, shrinkA=0, shrinkB=0))
ax.text(W + 1.4, P / 2, "period\n$p=15$", va="center", fontsize=8.5, color=INK2)
ax.text(W + 1.4, 1.5 * P - 3, "repeats", va="center", fontsize=8.5, color=INK2)
# the local rule: three cells at time t determine one cell at time t+1
t0, i0 = P + 8, L + 3                    # pattern 011 at time t gives 1 at time t+1
ax.add_patch(Rectangle((i0 - 1, t0), 3, 1, fc="none", ec=BLUE, lw=1.3, zorder=6))
ax.add_patch(Rectangle((i0, t0 + 1), 1, 1, fc="none", ec=BLUE, lw=1.3, zorder=6))
ax.annotate("local\nrule", xy=(i0 + 2, t0 + 1), xytext=(W + 1.4, t0 + 3.5), fontsize=8.5,
            color=BLUE, va="center",
            arrowprops=dict(arrowstyle="-", color=BLUE, lw=0.7, shrinkA=0, shrinkB=0))
ax.set_xlim(-0.2, W + 9.0)
ax.set_ylim(-0.2, T + 0.2)
ax.set_aspect("equal")
for s in ax.spines.values():
    s.set_visible(False)
ax.set_xticks([])
ax.set_yticks([])
ax.set_xlabel("space $x\\ \\longrightarrow$", labelpad=2, color=INK2)
ax.set_ylabel("time $t\\ \\longrightarrow$", labelpad=2, color=INK2)
fig.tight_layout(pad=0.15)
fig.savefig("spacetime_ca.pdf")
