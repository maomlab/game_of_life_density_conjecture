"""Is each component of the rotor zone self-balancing? (ROADMAP track B, rotor zone)

With the still-life rule as layer 1 (rotor_zone.still_flows on the stator set), the charge
L = need - net0 is positive only within distance 1 of a rotor.  The rotor zone (rotors and their 8
neighbours) splits into 8-connected components on the torus.  For each component: total positive
charge, total room (sum of -L where L < 0), and the balance (charge - room).  Balance <= 0 for
every component would let the second layer work component by component.
usage (from search/): python3 rotor_components.py NMAX"""
import json
import os
import sys
import numpy as np
from scipy.ndimage import label

import rotor_zone as RZ
import hb_p2_data_rule as D


def comps(A, B):
    S = A & B; Dd = (1 - A) & (1 - B); Rm = (S + Dd) == 0
    fH, fV = RZ.still_flows(S)
    net = fH + fV - np.roll(fH, 1, axis=1) - np.roll(fV, 1, axis=0)
    L = np.where(S == 1, 2, np.where(Dd == 1, -2, 0)) - net
    zone = np.zeros_like(Rm)
    for di in (-1, 0, 1):
        for dj in (-1, 0, 1):
            zone |= np.roll(Rm, (di, dj), axis=(0, 1))
    # 8-connected components with wrap-around: label a 3x3 tiling and fold back
    R_, C_ = A.shape
    big = np.tile(zone, (3, 3))
    lab, n = label(big, structure=np.ones((3, 3)))
    centre = lab[R_:2 * R_, C_:2 * C_]
    out = []
    for c in np.unique(centre[centre > 0]):
        m = centre == c
        out.append((int(np.maximum(L[m], 0).sum()), int(np.maximum(-L[m], 0).sum()), int(m.sum())))
    return out, L


def main(nmax):
    worst, n_conf, n_comp, bad = None, 0, 0, 0
    sources = [("torus", A, B) for A, B in D.configs(nmax, half_only=True)]
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs', 'layer2_violator_14.json')))
    A = np.array([[1 if ch in 'SX' else 0 for ch in r] for r in d['rows']]); B = np.array([[1 if ch in 'SY' else 0 for ch in r] for r in d['rows']])
    sources.append(("14x14 adversarial", A, B))
    for name, A, B in sources:
        cs, L = comps(A.astype(np.int64), B.astype(np.int64))
        n_conf += 1
        for ch, room, size in cs:
            n_comp += 1
            if ch > room:
                bad += 1
            if worst is None or ch - room > worst[0]:
                worst = (ch - room, ch, room, size, name, A.shape)
    print(f"{n_conf} configurations, {n_comp} rotor-zone components; components with more charge than room: {bad}")
    print(f"  largest balance (charge - room): {worst[0]} (charge {worst[1]}, room {worst[2]}, {worst[3]} cells; {worst[4]} {worst[5]})")


if __name__ == '__main__':
    main(int(sys.argv[1]))
