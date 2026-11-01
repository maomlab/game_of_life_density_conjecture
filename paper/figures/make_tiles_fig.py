"""TikZ figure of two 4 x 7 tiles whose arbitrary arrangements are still lifes of density 1/2
(search/sl_tiles.py), with a random arrangement (writes tiles.tex, which the paper inputs).
usage: python3 make_tiles_fig.py"""
import random

A = [".o.oo.o", ".o..o.o", ".oo.o.o", ".o..o.o"]
B = [".o.oo.o", ".o.o..o", ".o.o.oo", ".o.o..o"]


def cells(out, ox, oy, s, rows, diff=None, lw=0.3):
    h = len(rows)
    for r, row in enumerate(rows):
        for c, ch in enumerate(row):
            x, y = ox + c * s, oy + (h - 1 - r) * s
            fill = "live" if ch == "o" else "white"
            out.append(f"\\filldraw[fill={fill},draw=black!28,line width={lw}pt] "
                       f"({x:.3f},{y:.3f}) rectangle ++({s},{s});")
    if diff:
        for r, c in diff:
            x, y = ox + c * s, oy + (h - 1 - r) * s
            out.append(f"\\draw[accent,line width=0.9pt] ({x:.3f},{y:.3f}) rectangle ++({s},{s});")


diff = [(r, c) for r in range(4) for c in range(7) if A[r][c] != B[r][c]]
out = ["\\begin{tikzpicture}"]
s = 0.3
cells(out, 0, 0.4, s, A, diff)
out.append(f"\\node[font=\\small] at ({3.5 * s:.3f},-0.35) {{$A$}};")
cells(out, 2.55, 0.4, s, B, diff)
out.append(f"\\node[font=\\small] at ({2.55 + 3.5 * s:.3f},-0.35) {{$B$}};")
random.seed(7)
nr, nc, t = 3, 4, 0.16
grid = [[random.choice((A, B)) for _ in range(nc)] for _ in range(nr)]
rows = ["".join(grid[i][j][r] for j in range(nc)) for i in range(nr) for r in range(4)]
ox = 5.25
cells(out, ox, 0.0, t, rows, lw=0.15)
H = 4 * nr * t
for j in range(nc + 1):
    out.append(f"\\draw[black!60,line width=0.5pt] ({ox + 7 * j * t:.3f},0) -- ++(0,{H:.3f});")
for i in range(nr + 1):
    out.append(f"\\draw[black!60,line width=0.5pt] ({ox:.3f},{4 * i * t:.3f}) -- ++({7 * nc * t:.3f},0);")
out.append(f"\\node[font=\\small] at ({ox + 3.5 * nc * t:.3f},-0.35) {{a random arrangement}};")
out.append("\\end{tikzpicture}")
open("tiles.tex", "w").write("\n".join(out) + "\n")
print("wrote tiles.tex")
