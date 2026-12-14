"""How many of the explicit density-1/2 witnesses of the ground-state classes (results/local/A3x3_ground_witnesses.json)
contain windows of both the 69 classes and the other 66 classes of G (2026-12-14).  Every window of a witness
lies in G; a witness that mixes the two restarts the 69's cascade skeleton inside a genuine ground state."""
import json, sys, os
import numpy as np
sys.path.insert(0, 'search'); sys.path.insert(0, 'src')
from band_dump_check import CANON, check
from gol_density import pairwin
D = json.load(open('results/local/A3x3_ground_witnesses.json'))['witnesses']
reps165 = set(int(CANON[int(r)]) for r in json.load(open('runs/strip-eps3-A3x3/union_A3x3_eps3_classes.json')))
S69 = set(int(CANON[int(r)]) for r in json.load(open('hpc/units/data/S69_classes.json')))
G = set(int(CANON[int(r)]) for r in json.load(open('hpc/units/data/G134_classes.json')))
mix = 0; only69 = 0; noneof69 = 0
cnt = {}
for key, w in sorted(D.items()):
    r = check(w['dump'], reps165, set())
    g0, g1 = np.asarray(r['g0']), np.asarray(r['g1'])
    H, P = g0.shape
    cls = set()
    for i in range(H):
        for j in range(P):
            code = 0
            for di in (-1, 0, 1):
                for dr in (-1, 0, 1):
                    for t, g in ((0, g0), (1, g1)):
                        if g[(i + dr) % H, (j + di) % P]:
                            code |= 1 << pairwin.bit_index(di, dr, t)
            cls.add(int(CANON[code]))
    a, b = cls & S69, cls & (G - S69)
    assert cls <= G, (key, cls - G)
    if a and b: mix += 1
    elif a: only69 += 1
    else: noneof69 += 1
    cnt[key] = (len(a), len(b), H, P)
print(f'{len(D)} witnesses: {only69} only 69-classes, {noneof69} only G-minus-69, {mix} mixing both')
for k, v in list(cnt.items())[:200]:
    if v[0] and v[1]: print(k, v)
