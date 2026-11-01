"""Gallery of dense oscillators found by the torus enumeration (search/torus/cycles.c):
eight of average density exactly 1/2 (still lifes and period 2) and eight of longer period
(the densest found for their period on small tori, or with a phase denser than 1/2); each panel
shows the densest phase, with one unit cell of its lattice of periods shaded (the parallelogram
spanned by a reduced basis).  Each is given by its torus <(a,0),(s,b)> and a state
(bit i + a j).  usage: python3 make_gallery.py"""
import numpy as np
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Polygon

LIVE, DEAD, GRIDC, INK2 = "#26324a", "#fbfaf7", "#cfcdc6", "#52514e"
ACCENT = "#2a78d6"
plt.rcParams.update({"font.family": "serif", "font.size": 8, "mathtext.fontset": "cm",
                     "pdf.fonttype": 42})

EXAMPLES = [                       # (a, b, s, state, label)
    (2, 2, 1, 5, "offset dominoes"),
    (8, 1, 3, 15, "staircase"),
    (12, 1, 5, 189, "zigzag"),
    (16, 1, 3, 50985, "irregular"),
    (1, 4, 0, 3, "Venetian blinds"),
    (5, 5, 0, 27883534, "$5\\times5$ torus"),
    (4, 5, 1, 63631, "bricks with holes"),
    (12, 1, 5, 175, "irregular"),
    (13, 2, 2, 33531909, ""),
    (11, 2, 2, 1092605, ""),
    (9, 3, 2, 89434837, ""),
    (10, 2, 4, 663009, ""),
    (5, 5, 0, 28950823, ""),
    (6, 4, 3, 10671429, ""),
    (2, 8, 1, 61695, "Elkies: "),
    (1, 29, 0, 328203999, "rule 22: "),
]


def square(a, b, s, state):
    """the configuration as an N x N periodic array (N = ab), rows y, columns x"""
    N = a * b
    g = np.zeros((N, N), dtype=np.uint8)
    for Y in range(N):
        q, j = divmod(Y, b)
        for X in range(N):
            g[Y, X] = (state >> (((X - q * s) % a) + a * j)) & 1
    return g


def step(g):
    n = sum(np.roll(np.roll(g, dy, 0), dx, 1)
            for dy in (-1, 0, 1) for dx in (-1, 0, 1) if (dy, dx) != (0, 0))
    return ((n == 3) | ((g == 1) & (n == 2))).astype(np.uint8)


def orbit(g):
    out = [g]
    while not np.array_equal(step(out[-1]), out[0]):
        out.append(step(out[-1]))
    return out


def unit_cell(gs):
    """a reduced basis of the lattice of translations (dx, dy) that fix every phase in gs"""
    N = gs[0].shape[0]
    per = [(dx, dy) for dy in range(N) for dx in range(N)
           if all(np.array_equal(np.roll(g, (dy, dx), (0, 1)), g) for g in gs)]
    w = min([dx for dx, dy in per if dy == 0 and dx > 0] + [N])
    h, s = min([(dy, dx) for dx, dy in per if dy > 0] + [(N, 0)])
    u, v = np.array([w, 0]), np.array([s % w, h])          # Hermite normal form
    while True:                                            # Gauss reduction
        if u @ u > v @ v:
            u, v = v, u
        m = int(round((u @ v) / (u @ u)))
        if m == 0:
            return u, v
        v = v - m * u


P = 12
fig, axs = plt.subplots(4, 4, figsize=(5.4, 6.3))
for ax, (a, b, s, st, lab) in zip(axs.flat, EXAMPLES):
    ph = orbit(square(a, b, s, st))
    N = a * b
    dens = [int(g.sum()) / (N * N) for g in ph]
    from fractions import Fraction as F
    fr = [F(int(g.sum()), N * N) for g in ph]
    avg = sum(fr) / len(fr)
    assert avg <= F(1, 2)
    top = max(range(len(ph)), key=lambda k: fr[k])          # show the densest phase
    g = np.tile(ph[top], (P // N + 1, P // N + 1))[:P, :P]
    for y in range(P):
        for x in range(P):
            ax.add_patch(Rectangle((x, P - 1 - y), 1, 1, fc=LIVE if g[y, x] else DEAD,
                                   ec=GRIDC, lw=0.2))
    u, v = unit_cell(ph)
    u, v = u * [1, -1], v * [1, -1]                         # rows run downward in the plot
    o = np.round(np.array([P / 2, P / 2]) - (u + v) / 2)   # centre the cell in the patch
    poly = np.array([o, o + u, o + u + v, o + v])
    ax.add_patch(Polygon(poly, closed=True, fc=ACCENT, alpha=0.32, ec="none", zorder=3))
    ax.add_patch(Polygon(poly, closed=True, fill=False, ec=ACCENT, lw=1.3, zorder=4,
                         clip_on=True))
    ax.set_xlim(-0.1, P + 0.1); ax.set_ylim(-0.1, P + 0.1); ax.set_aspect("equal"); ax.axis("off")
    if len(ph) == 1:
        sub = "still life"
    elif len(ph) == 2:
        sub = "period 2: " + ", ".join(str(x) for x in fr)
    else:
        sub = f"period {len(ph)}, average {float(avg):.3f}"
        lab = f"{lab}max phase {fr[top]}"
    hot = fr[top] > F(1, 2)                  # orange title: some phase is denser than 1/2
    ax.set_title(f"{lab}\n{sub}", fontsize=6.6, color="#d4561f" if hot else INK2, pad=1.5,
                 linespacing=1.1)
    print(lab, len(ph), dens)
fig.tight_layout(pad=0.15, h_pad=0.5, w_pad=0.4)
fig.savefig("gallery_half.pdf")
