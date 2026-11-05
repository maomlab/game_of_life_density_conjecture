"""Diagrams of dangerous_configurations.tex:
  windows.pdf   the 3x3 pair window and examples of allowed and glue windows;
  family.pdf    a configuration invariant under (a, b) is a word along d = b i - a j: the (3,1) glue
                crystal in the plane with one window, and its two phase words with the glue per position;
  crystals.pdf  the glue crystals (kappa* minimizers) of the families with |a| + |b| <= 10, phase x with the centres of
                its glue windows (x, F x) tinted.
usage: python3 make_diagrams.py"""
import json

import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch, Rectangle  # noqa: E402

from gluelib import ALLOWED, CELLS, code, family_config, glue_map, halforbit, orbit41  # noqa: E402

LIVE, DEAD, GRIDC, INK, INK2, MUTED = "#26324a", "#fbfaf7", "#cfcdc6", "#0b0b0b", "#52514e", "#8a8984"
GLUE, GLUE_EDGE, OK = "#f6b89a", "#eb6834", "#2a78d6"
plt.rcParams.update({"font.family": "serif", "font.size": 8.5, "mathtext.fontset": "cm",
                     "pdf.fonttype": 42})


def grid(ax, g, x0, y0, tint=None, lw=0.4, s=1.0):
    """Draw grid g (rows top to bottom) with lower-left corner (x0, y0)."""
    H, L = len(g), len(g[0])
    for r in range(H):
        for c in range(L):
            fc = LIVE if g[r][c] else (GLUE if tint is not None and tint[r][c] else DEAD)
            ax.add_patch(Rectangle((x0 + c * s, y0 + (H - 1 - r) * s), s, s, fc=fc, ec=GRIDC, lw=lw))


def window_grids(cd):
    """The two 3 x 3 blocks of a pair-window code (rows dy = -1, 0, 1 from top)."""
    out = [[[0] * 3 for _ in range(3)] for _ in range(2)]
    for n, (dx, dy, t) in enumerate(CELLS):
        out[t][dy + 1][dx + 1] = (cd >> n) & 1
    return out


def find(x, pred):
    H, L = len(x[0]), len(x[0][0])
    for tau in (0, 1):
        for j in range(H):
            for i in range(L):
                c = code(x, i, j, tau)
                if pred(c):
                    return c
    raise ValueError


mask = (1 << 9) - 1
half, cr31, o41 = halforbit(), family_config("3,1"), orbit41()
ex = [("allowed: static", find(half, lambda c: c in ALLOWED and (c & mask) == (c >> 9) and 3 <= bin(c).count("1") // 2)),
      ("allowed: from a density-$\\frac{1}{2}$ orbit", find(half, lambda c: c in ALLOWED and (c & mask) != (c >> 9))),
      ("glue: $(3,1)$ crystal", find(cr31, lambda c: c not in ALLOWED)),
      ("glue: $41$-cell orbit", find(o41, lambda c: c not in ALLOWED and bin(c).count("1") >= 8))]

fig, ax = plt.subplots(figsize=(6.6, 1.85))
x = 0.0
for k, (lab, cd) in enumerate(ex):
    g0, g1 = window_grids(cd)
    glue = cd not in ALLOWED
    grid(ax, g0, x, 0)
    grid(ax, g1, x + 3.6, 0)
    ax.add_patch(Rectangle((x - 0.25, -0.25), 7.1, 3.5, fc="none", ec=GLUE_EDGE if glue else OK, lw=1.2,
                           ls="-" if glue else (0, (3, 1.5))))
    ax.text(x + 1.5, -0.65, "$x$", ha="center", va="top", fontsize=8, color=INK2)
    ax.text(x + 5.1, -0.65, "$F(x)$", ha="center", va="top", fontsize=8, color=INK2)
    ax.text(x + 3.3, 3.6, lab, ha="center", va="bottom", fontsize=8, color=INK)
    for xx in (x + 1.5, x + 5.1):
        ax.add_patch(Rectangle((xx - 0.5, 1), 1, 1, fc="none", ec=INK, lw=0.9))
    x += 8.6
ax.set_xlim(-0.5, x - 1.3)
ax.set_ylim(-1.6, 4.6)
ax.set_aspect("equal")
ax.axis("off")
fig.tight_layout(pad=0.1)
fig.savefig("windows.pdf")
plt.close(fig)
print("wrote windows.pdf", [hex(c) for _, c in ex])

# ------------------------------------------------------------------ family = word
c = json.load(open("crystals.json"))["3,1"]
a, b, L = 3, 1, 25
w0, w1, gl = c["w0"], c["w1"], c["glue"]
P, Q = 18, 9                              # patch width, height
I0, J0 = 7, 4                             # window centre in the patch (column, row from the top)
fig = plt.figure(figsize=(6.6, 3.2))
ax = fig.add_axes([0.0, 0.30, 0.52, 0.70])
patch = [[int(w0[(b * i - a * j) % L]) for i in range(P)] for j in range(Q)]
grid(ax, patch, 0, 0)
d0 = b * I0 - a * J0
for dy in (-1, 0, 1):
    for dx in (-1, 0, 1):
        i, j = I0 + dx, J0 + dy
        dd = b * i - a * j - d0
        ax.text(i + 0.5, Q - 1 - j + 0.5, f"{dd:+d}" if dd else "0", ha="center", va="center", fontsize=6.3,
                color="white" if patch[j][i] else INK)
ax.add_patch(Rectangle((I0 - 1, Q - 1 - J0 - 1), 3, 3, fc="none", ec=GLUE_EDGE, lw=1.6))
ax.text(P + 0.2, Q - 0.5, f"$x(i,j) = w(i-3j)$\nperiod vector $(3,1)$", fontsize=7.5, color=INK, va="top")
ax.set_xlim(-0.2, P + 7.5)
ax.set_ylim(-0.2, Q + 0.2)
ax.set_aspect("equal")
ax.axis("off")
fig.text(0.0, 0.985, "(a)", fontsize=8.5, fontweight="bold", va="top")
# (b) the words
bx = fig.add_axes([0.0, 0.0, 1.0, 0.30])
for row, (lab, w) in enumerate((("$w_0$ (phase $x$)", w0), ("$w_1$ (phase $F(x)$)", w1))):
    y = 1.6 - row * 1.15
    for n in range(L):
        bx.add_patch(Rectangle((n, y), 1, 1, fc=LIVE if w[n] == "1" else DEAD, ec=GRIDC, lw=0.4))
    bx.text(-0.4, y + 0.5, lab, ha="right", va="center", fontsize=7.5, color=INK)
y = 1.6 - 2 * 1.15
for n in range(L):
    bx.add_patch(Rectangle((n, y), 1, 1, fc=GLUE if gl[n] != "0" else DEAD, ec=GRIDC, lw=0.4))
    bx.text(n + 0.5, y + 0.5, gl[n], ha="center", va="center", fontsize=6.3, color=INK)
bx.text(-0.4, y + 0.5, "glue windows", ha="right", va="center", fontsize=7.5, color=INK)
bx.add_patch(Rectangle((d0 % L - 4, -0.8), 9, 3.5, fc="none", ec=GLUE_EDGE, lw=1.3))
bx.text(L + 0.5, 1.6 + 0.5, "period $25$:\n$24$ of $50$ cell-phases live,\nall $50$ windows glue",
        fontsize=7.3, color=INK, va="top")
bx.set_xlim(-9.5, L + 10.5)
bx.set_ylim(-1.0, 2.9)
bx.set_aspect("equal")
bx.axis("off")
bx.set_title("(b)", loc="left", fontsize=8.5, fontweight="bold", x=0.0)
# (c) the de Bruijn edge
cx = fig.add_axes([0.55, 0.34, 0.45, 0.60])
cx.axis("off")
cx.set_xlim(0, 10)
cx.set_ylim(0, 6.2)
for k, (x0, lab) in enumerate(((0.3, "$u$"), (5.6, "$v$"))):
    cx.add_patch(Rectangle((x0, 3.6), 4.0, 1.0, fc="#eef3fb", ec=OK, lw=0.9))
    cx.text(x0 + 2.0, 4.1, f"state {lab}: positions\n$d-4,\\dots,d+3$" if k == 0 else
            f"state {lab}: positions\n$d-3,\\dots,d+4$", ha="center", va="center", fontsize=6.9, color=INK)
cx.add_patch(FancyArrowPatch((4.35, 4.1), (5.55, 4.1), arrowstyle="-|>", mutation_scale=9, color=OK, lw=1.1))
cx.text(5.0, 5.0, "edge = window at $d$", ha="center", fontsize=7.2, color=INK)
cx.text(5.0, 2.5, r"$q\,(1-\mathrm{wt})-p\,g+h(u)-h(v)\;\geq\;0$", ha="center", fontsize=9, color=INK)
cx.text(5.0, 1.45, "wt: live cells at $d$ (both phases); $g$: glue windows at $d$;\n"
        "$h$: integer potential; summed along a cycle,\nthe $h$ terms cancel: deficit $\\geq (p/q)\\cdot$glue",
        ha="center", va="top", fontsize=6.9, color=INK2)
fig.text(0.55, 0.985, "(c)", fontsize=8.5, fontweight="bold", va="top")
fig.savefig("family.pdf")
plt.close(fig)
print("wrote family.pdf")

# ------------------------------------------------------------------ crystal gallery
crys = json.load(open("crystals.json"))
order = ["2,1", "3,1", "3,2", "4,1", "5,1", "5,2", "4,3", "6,1", "7,1", "5,3", "8,1", "7,2", "5,4", "9,1",
         "7,3"]
fig, axs = plt.subplots(3, 5, figsize=(6.6, 5.2))
for ax in axs.ravel()[len(order):]:
    ax.axis("off")
S = 16
for ax, name in zip(axs.ravel(), order):
    x = family_config(name)
    g = glue_map(x)
    H, Lw = len(x[0]), len(x[0][0])
    pt = [[x[0][j % H][i % Lw] for i in range(S)] for j in range(S)]
    tt = [[g[0][j % H][i % Lw] for i in range(S)] for j in range(S)]
    grid(ax, pt, 0, 0, tint=tt, lw=0.25)
    cc = crys[name]
    Lc = len(cc["w0"])
    live = cc["w0"].count("1") + cc["w1"].count("1")
    nglue = sum(int(v) for v in cc["glue"])
    ax.set_title(f"$({name})$:  $\\kappa^\\ast=1/{cc['kappa'][1]}$", fontsize=8, color=INK, pad=3)
    ax.text(S / 2, -0.5, f"period {Lc}\nlive {live}/{2 * Lc}, glue {nglue}/{2 * Lc}", ha="center", va="top",
            fontsize=6.6, color=INK2, linespacing=1.15)
    ax.set_xlim(-0.2, S + 0.2)
    ax.set_ylim(-4.6, S + 0.2)
    ax.set_aspect("equal")
    ax.axis("off")
fig.tight_layout(pad=0.2, w_pad=0.6, h_pad=0.4)
fig.savefig("crystals.pdf")
plt.close(fig)
print("wrote crystals.pdf")

# ------------------------------------------------------------------ the 8 x 14 witness
# a density-1/2 oscillator of vertical period 8 (search/logs/vperiod_witness_8.json, extract_data.py):
# phases x and F(x), repeated twice in both directions, with the centres of its windows outside the
# list of 1191 tinted ((x, F x) on x, (F x, x) on F(x)); all of them lie in A1
wt = json.load(open("witness.json"))
X, Y = wt["x"]
G0, G1 = wt["glue_old"]
fig, axs = plt.subplots(1, 2, figsize=(6.6, 2.5))
for ax, ph, gl, lab in ((axs[0], X, G0, "$x$"), (axs[1], Y, G1, "$F(x)$")):
    H, Lw = len(ph), len(ph[0])
    pt = [[ph[(2 * H - 1 - j) % H][i % Lw] for i in range(2 * Lw)] for j in range(2 * H)]
    tt = [[gl[(2 * H - 1 - j) % H][i % Lw] for i in range(2 * Lw)] for j in range(2 * H)]
    grid(ax, pt, 0, 0, tint=tt, lw=0.25)
    ax.add_patch(Rectangle((0, H), Lw, H, fc="none", ec=INK, lw=0.9))
    ax.set_title(lab, fontsize=8.5, color=INK, pad=3)
    ax.set_xlim(-0.3, 2 * Lw + 0.3)
    ax.set_ylim(-0.3, 2 * H + 0.3)
    ax.set_aspect("equal")
    ax.axis("off")
fig.tight_layout(pad=0.2, w_pad=1.0)
fig.savefig("witness.pdf")
plt.close(fig)
print("wrote witness.pdf")
