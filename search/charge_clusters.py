"""Clusters of charge for the second layer (ROADMAP track B, rotor zone).

With the still-life rule as layer 1 the charge L = need - net0 > 0 sits within distance 1 of a
rotor.  The capacity-free Hall condition at radius R (charge in X <= room within distance R of X)
splits over sets whose R-balls are disjoint, so a violator can be taken with its charged cells
linked at L1 distance <= 2R.  This measures the linked clusters (on the torus; a cluster that
wraps around is reported as such) and, per cluster, charge against room within distance R.
If clusters were bounded the second layer would be a finite check.
usage (from search/): python3 charge_clusters.py NMAX [R]"""
import json
import os
import sys
from collections import Counter
import numpy as np

import hb_p2_data_rule as D
import rotor_components as RC


def l1_ball(R):
    return [(di, dj) for di in range(-R, R + 1) for dj in range(-R, R + 1) if abs(di) + abs(dj) <= R]


def clusters(L, R):
    """Union-find over charged cells, linked at torus L1 distance <= 2R; wrap detection by offsets."""
    R_, C_ = L.shape
    pos = [tuple(p) for p in np.argwhere(L > 0)]
    idx = {p: k for k, p in enumerate(pos)}
    parent = list(range(len(pos)))
    off = [(0, 0)] * len(pos)          # offset of each node relative to its parent (in the cover)
    wraps = set()

    def find(a):
        if parent[a] == a:
            return a, (0, 0)
        r, o = find(parent[a])
        parent[a] = r
        off[a] = (off[a][0] + o[0], off[a][1] + o[1])
        return r, off[a]

    for k, (i, j) in enumerate(pos):
        for di, dj in l1_ball(2 * R):
            if (di, dj) == (0, 0):
                continue
            q = ((i + di) % R_, (j + dj) % C_)
            m = idx.get(q)
            if m is None:
                continue
            # in the cover, node m sits at (i+di, j+dj); its lift relative to k is (i+di - qi, ...)
            lift = (i + di - q[0], j + dj - q[1])
            ra, oa = find(k)
            rb, ob = find(m)
            # T(m) - T(k) = lift; offsets are T(node) - T(root), in units of whole periods (scaled)
            if ra == rb:
                if (ob[0] - oa[0] - lift[0], ob[1] - oa[1] - lift[1]) != (0, 0):
                    wraps.add(ra)
            else:
                parent[rb] = ra
                off[rb] = (oa[0] - ob[0] + lift[0], oa[1] - ob[1] + lift[1])
    groups = {}
    for k in range(len(pos)):
        r, _ = find(k)
        groups.setdefault(r, []).append(pos[k])
    wrap_roots = {find(r)[0] for r in wraps}
    return [(g, r in wrap_roots) for r, g in groups.items()]


def main(nmax, R):
    sizes, wrapping, n_conf, worst = Counter(), 0, 0, None
    sources = [("torus", A, B) for A, B in D.configs(nmax, half_only=True)]
    here = os.path.dirname(os.path.abspath(__file__))
    d = json.load(open(os.path.join(here, 'logs', 'layer2_violator_14.json')))
    A = np.array([[1 if ch in 'SX' else 0 for ch in r] for r in d['rows']])
    B = np.array([[1 if ch in 'SY' else 0 for ch in r] for r in d['rows']])
    sources.append(("14x14 adversarial", A, B))
    ball = l1_ball(R)
    for name, A, B in sources:
        _, L = RC.comps(A.astype(np.int64), B.astype(np.int64))
        n_conf += 1
        R_, C_ = L.shape
        for g, wr in clusters(L, R):
            if wr:
                wrapping += 1
                continue
            sizes[len(g)] += 1
            nb = {((i + di) % R_, (j + dj) % C_) for (i, j) in g for di, dj in ball}
            charge = sum(int(L[p]) for p in g)
            room = sum(max(-int(L[p]), 0) for p in nb)
            if worst is None or len(g) > worst[0]:
                worst = (len(g), charge, room, name, A.shape)
    print(f"R = {R}: {n_conf} configurations; non-wrapping charge clusters by size "
          f"{sorted(sizes.items())}; wrapping clusters {wrapping}", flush=True)
    if worst:
        print(f"  largest non-wrapping cluster: {worst[0]} charged cells, charge {worst[1]}, room within R {worst[2]} ({worst[3]} {worst[4]})")


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 2)
