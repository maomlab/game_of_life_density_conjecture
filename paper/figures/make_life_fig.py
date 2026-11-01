"""TikZ code for the introductory Game of Life figure (writes life_intro.tex, which the paper
inputs).  usage: python3 make_life_fig.py"""

NB = [(dx, dy) for dx in (-1, 0, 1) for dy in (-1, 0, 1) if (dx, dy) != (0, 0)]


def life(cells, w, h):
    """one generation on a w x h patch surrounded by dead cells"""
    cnt = {(i, j): sum((i + dx, j + dy) in cells for dx, dy in NB)
           for i in range(w) for j in range(h)}
    return cnt, {v for v, k in cnt.items() if k == 3 or (k == 2 and v in cells)}


def grid(out, ox, oy, w, h, s, cells, counts=None, shade=(), mark=None):
    for i in range(w):
        for j in range(h):
            x, y = ox + i * s, oy + j * s
            fill = "live" if (i, j) in cells else ("accent!22" if (i, j) in shade else "white")
            out.append(f"\\filldraw[fill={fill},draw=black!28,line width=0.3pt] "
                       f"({x:.3f},{y:.3f}) rectangle ++({s},{s});")
            if counts and counts.get((i, j)):
                col = "white" if (i, j) in cells else "black!75"
                out.append(f"\\node[font=\\tiny,text={col}] at ({x + s / 2:.3f},{y + s / 2:.3f}) "
                           f"{{{counts[(i, j)]}}};")
    if mark:
        i, j = mark
        out.append(f"\\draw[accent,line width=1.1pt] ({ox + i * s:.3f},{oy + j * s:.3f}) "
                   f"rectangle ++({s},{s});")
        out.append(f"\\node[font=\\scriptsize] at ({ox + (i + .5) * s:.3f},{oy + (j + .5) * s:.3f})"
                   f" {{$v$}};")


out = ["\\begin{tikzpicture}"]
# (a) the eight neighbours of v
s = 0.5
grid(out, 0, 0.35, 3, 3, s, set(), shade=[(i, j) for i in range(3) for j in range(3)
                                          if (i, j) != (1, 1)], mark=(1, 1))
out.append("\\node[font=\\small] at (0.75,-0.95) {(\\textbf{a})};")
# (b) the blinker, with live-neighbour counts
s = 0.36
b0 = {(1, 2), (2, 2), (3, 2)}
c0, b1 = life(b0, 5, 5)
c1, b2 = life(b1, 5, 5)
assert b2 == b0 and b1 == {(2, 1), (2, 2), (2, 3)}
grid(out, 2.4, 0.18, 5, 5, s, b0, counts=c0)
grid(out, 5.2, 0.18, 5, 5, s, b1, counts=c1)
out.append("\\draw[->,thick,black!70] (4.35,1.08) -- node[above,font=\\small] {$F$} (5.05,1.08);")
out.append("\\draw[->,thick,black!70] (6.1,0.1) .. controls (5.6,-0.45) and (3.8,-0.45) .. "
           "node[below,font=\\small] {$F$} (3.3,0.1);")
out.append("\\node[font=\\small] at (4.70,-0.95) {(\\textbf{b})};")
# (c) a patch of the stripe agar: live iff the column index is even
s = 0.3
stripes = {(i, j) for i in range(9) for j in range(7) if i % 2 == 0}
grid(out, 7.9, 0.0, 9, 7, s, stripes)
out.append("\\node[font=\\small] at (9.25,-0.95) {(\\textbf{c})};")
out.append("\\end{tikzpicture}")
open("life_intro.tex", "w").write("\n".join(out) + "\n")
