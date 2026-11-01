"""TikZ figure of the pieces of the optimal 3x3 period-2 pseudo-measure (writes pieces.tex, which the
paper inputs), from pieces.json (written by search/p2_pieces.py).  usage: python3 make_pieces_fig.py"""
import json
import os

here = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(here, "pieces.json")))


def cells(out, ox, oy, s, grid, other, centre=False):
    """grid[j][i] (row j from the bottom); stator cells (live in both phases) dark, rotor cells
    (live in this phase only) blue."""
    h, w = len(grid), len(grid[0])
    for j in range(h):
        for i in range(w):
            v, u = grid[j][i], other[j][i]
            fill = ("live" if u else "accent") if v else "white"
            out.append(f"\\filldraw[fill={fill},draw=black!28,line width=0.3pt] "
                       f"({ox + i * s:.3f},{oy + j * s:.3f}) rectangle ++({s},{s});")
    if centre:
        out.append(f"\\draw[seam,line width=0.9pt] ({ox + s:.3f},{oy + s:.3f}) rectangle ++({s},{s});")


out = ["\\begin{tikzpicture}"]
# (a) the 25-cell oscillator, both phases, 10 x 10 cells
P0, P1 = d["orbit"]["phases"]
s = 0.2
cells(out, 0, 0, s, P0, P1)
cells(out, 2.3, 0, s, P1, P0)
out.append(f"\\node[font=\\scriptsize] at (1.0,-0.25) {{phase 1}};")
out.append(f"\\node[font=\\scriptsize] at (3.3,-0.25) {{phase 2}};")
out.append("\\node[font=\\small] at (2.15,-0.75) {(\\textbf{a})};")


def pieces(items, ox, label):
    s = 0.28
    for k, it in enumerate(items):
        y = 2.0 - k * 1.05
        a, b = it["phases"]
        cells(out, ox, y - 0.2, s, a, b, centre=True)
        cells(out, ox + 1.0, y - 0.2, s, b, a, centre=True)
        out.append(f"\\node[font=\\scriptsize,anchor=west] at ({ox + 1.95:.2f},{y + 0.22:.2f}) "
                   f"{{{100 * it['mass']:.2f}\\%}};")
    out.append(f"\\node[font=\\small] at ({ox + 1.1:.2f},-0.75) {{(\\textbf{{{label}}})}};")


pieces(d["genuine"], 5.3, "b")
pieces(d["glue"], 8.7, "c")
out.append("\\end{tikzpicture}")
open(os.path.join(here, "pieces.tex"), "w").write("\n".join(out) + "\n")
print("wrote pieces.tex")
