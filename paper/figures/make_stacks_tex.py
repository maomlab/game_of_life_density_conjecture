"""TikZ overlay for the stack renders: a density label beside every layer (orange when the phase
is denser than 1/2) and the period and average under each stack.  Writes stacks.tex.
usage: python3 make_stacks_tex.py   (after make_stacks.py and the Blender renders)"""
import json
from fractions import Fraction as F

PANELS = [("p2", "(\\textbf{a}) period 2"), ("p5", "(\\textbf{b}) period 5"), ("p6", "(\\textbf{c}) period 6, Elkies")]
out = []
for k, (name, title) in enumerate(PANELS):
    d = json.load(open(f"stack_{name}.json"))
    an = json.load(open(f"stack_{name}_anchors.json"))["anchors"]
    out.append("\\begin{minipage}[b]{0.32\\linewidth}\\centering")
    out.append("\\begin{tikzpicture}")
    out.append(f"\\node[anchor=south west,inner sep=0] (img) at (0,0) "
               f"{{\\includegraphics[width=0.64\\linewidth]{{figures/stack_{name}.png}}}};")
    out.append("\\begin{scope}[x={(img.south east)},y={(img.north west)}]")
    for t, ((x, y), lab) in enumerate(zip(an, d["labels"])):
        hot = F(lab) > F(1, 2)
        col = "seam" if hot else "black!70"
        out.append(f"\\node[anchor=west,font=\\scriptsize,text={col}] at ({x:.3f},{y:.3f}) "
                   f"{{$t{{=}}{t}$: ${lab}$}};")
    out.append("\\end{scope}\\end{tikzpicture}\\\\[1pt]")
    out.append(f"{{\\small {title}}}\\\\{{\\scriptsize average ${d['average']}$}}")
    out.append("\\end{minipage}" + ("\\hfill" if k < len(PANELS) - 1 else ""))
open("stacks.tex", "w").write("\n".join(out) + "\n")
print("\n".join(out[:8]))
