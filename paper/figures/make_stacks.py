"""Inputs for stack_blender.py: three oscillators whose single phases exceed density 1/2.
usage: python3 make_stacks.py   (writes stack_*.json; then render each with Blender)"""
import json
from fractions import Fraction as F
import numpy as np

P = 8
EXAMPLES = {                         # name: (a, b, s, state) on the torus <(a,0),(s,b)>
    "p2": (5, 5, 0, 27883534),       # phases 12/25, 13/25: average exactly 1/2
    "p5": (9, 3, 2, 89434837),       # phases 14/27, 10/27, 10/27, 4/9, 4/9
    "p6": (2, 8, 1, 61695),          # Elkies' period-6 oscillator: 3/4, 1/4, 1/4, ...
}


def square(a, b, s, state):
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


for name, (a, b, s, st) in EXAMPLES.items():
    ph = [square(a, b, s, st)]
    while not np.array_equal(step(ph[-1]), ph[0]):
        ph.append(step(ph[-1]))
    N = a * b
    fr = [F(int(g.sum()), N * N) for g in ph]
    patch = [np.tile(g, (P // N + 1, P // N + 1))[:P, :P].tolist() for g in ph]
    json.dump({"phases": patch, "dens": [float(x) for x in fr], "labels": [str(x) for x in fr],
               "average": str(sum(fr) / len(fr)), "ortho": 36.0},
              open(f"stack_{name}.json", "w"))
    print(name, len(ph), [str(x) for x in fr], "average", sum(fr) / len(fr))
