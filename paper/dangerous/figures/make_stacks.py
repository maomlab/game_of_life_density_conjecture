"""Inputs for glue_stack_blender.py: a density-1/2 orbit (no glue), the (3,1) glue crystal and the
deficit-1 orbit on 41 cells, each as a P x P patch of both phases with its glue map.
usage: python3 make_stacks.py   (writes stack_*.json; then render each with Blender, see Makefile)"""
import json
import os

from gluelib import family_config, glue_map, halforbit, orbit41, patch

P = 12
for name, x in (("half", halforbit()), ("crystal31", family_config("3,1")), ("orbit41", orbit41())):
    g = glue_map(x)
    gp = patch(g, P)
    xp = patch(x, P)
    H, L = len(x[0]), len(x[0][0])
    tot = sum(map(sum, g[0])) + sum(map(sum, g[1]))
    print(f"{name}: torus patch {L}x{H}, glue windows {tot} of {2 * L * H}, "
          f"in the {P}x{P} patch {sum(map(sum, gp[0])) + sum(map(sum, gp[1]))} of {2 * P * P}")
    json.dump({"phases": xp, "glue": gp, "gap": 5.0, "ortho": 26.0, "elev": 30},
              open(f"stack_{name}.json", "w"))

# a band of (3,2) glue crystal in a density-1/2 history (junction.json, from junction.py)
if os.path.exists("junction.json"):
    jn = json.load(open("junction.json"))
    a, b, w0, w1 = jn["a"], jn["b"], jn["w0"], jn["w1"]
    L = len(w0)
    PJ = 24
    x = [[[int(w[(b * i - a * j) % L]) for i in range(L)] for j in range(L)] for w in (w0, w1)]
    g = glue_map(x)
    gw = [0] * L                                                # glue windows per word position d
    for j in range(L):
        for i in range(L):
            gw[(b * i - a * j) % L] = g[0][j][i] + g[1][j][i]
    # centre the patch on the middle of the glue band
    idx = [d for d in range(L) if gw[d]]
    runs, cur = [], [idx[0]]
    for d in idx[1:]:
        if d - cur[-1] <= 6:
            cur.append(d)
        else:
            runs.append(cur)
            cur = [d]
    runs.append(cur)
    band = max(runs, key=len)
    target = (band[0] + band[-1]) // 2
    dist = lambda v: min(v % L, -v % L)
    i0 = min(range(L), key=lambda i: dist(b * (i + PJ // 2) - a * (PJ // 2) - target))
    xp, gp = patch(x, PJ, i0, 0), patch(g, PJ, i0, 0)
    print(f"junction: word length {L}, deficit {jn['deficit']}, glue {jn['glue']} of {2 * L}, glue band "
          f"{band[0]}..{band[-1]}; patch glue {sum(map(sum, gp[0])) + sum(map(sum, gp[1]))} of {2 * PJ * PJ}")
    json.dump({"phases": xp[:1], "glue": gp[:1], "gap": 6.0, "ortho": 35.0, "elev": 34, "res": [1800, 1300]},
              open("stack_junction.json", "w"))
