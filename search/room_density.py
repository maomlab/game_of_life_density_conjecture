"""Absorbing room left by the layer-1 rule, per window (ROADMAP track B, defect transport).

For the 1x4 rule, L(v) = need(v) - net0(v) (need = 2, -2, 0 at stators, dead cells, rotors); a cell
with L < 0 can absorb -L half-units of repair.  The large-set regime of the second layer needs room
of positive density near every boundary.  This reports, for each configuration, the least total
room sum(L-) and the largest total charge sum(L+) over all (2r+1) x (2r+1) windows, r = 1..4.
Configurations: density-1/2 orbits of tori <= NMAX cells, the 12 kinds, the 14x14 second-layer
violator.  usage (from search/): python3 room_density.py NMAX"""
import json
import os
import sys
from collections import defaultdict
import numpy as np

os.environ.setdefault('CTX', '1x4')
import defect_transport as T     # noqa: E402
import hb_p2_data_rule as D      # noqa: E402


def charges(A, B, tables):
    (kH, vH), (kV, vV) = tables
    H, V = D.contexts(A, B)
    fH = T.phi_of(kH, vH, H.ravel()).reshape(A.shape)
    fV = T.phi_of(kV, vV, V.ravel()).reshape(A.shape)
    net0 = fH + fV - np.roll(fH, 1, axis=1) - np.roll(fV, 1, axis=0)
    ty = T.cell_types(A, B)
    need = np.where(ty == 2, 2.0, np.where(ty == 1, -2.0, 0.0))
    return need - net0


def window_sums(M, r):
    out = np.zeros_like(M)
    for di in range(-r, r + 1):
        for dj in range(-r, r + 1):
            out += np.roll(M, (di, dj), axis=(0, 1))
    return out


def main(nmax):
    rule = T.fit(22)
    tables = (T.lookup(rule, 'H'), T.lookup(rule, 'V'))
    confs = [(f"torus {A.shape[0]}", A, B) for A, B in D.configs(nmax, half_only=True)]
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs', 'layer2_violator_14.json')))
    A = np.array([[1 if ch in 'SX' else 0 for ch in r] for r in d['rows']])
    B = np.array([[1 if ch in 'SY' else 0 for ch in r] for r in d['rows']])
    confs.append(("violator 14x14", A, B))
    worst = defaultdict(lambda: [1e9, None, -1e9, None])
    zero = defaultdict(int)
    for name, A, B in confs:
        L = charges(A.astype(np.int64), B.astype(np.int64), tables)
        room, chg = np.maximum(0, -L), np.maximum(0, L)
        for r in (1, 2, 3, 4):
            if 2 * r + 1 > min(A.shape):
                continue
            rs, cs = window_sums(room, r), window_sums(chg, r)
            w = worst[r]
            if rs.min() < w[0]:
                w[0], w[1] = rs.min(), name
            if cs.max() > w[2]:
                w[2], w[3] = cs.max(), name
            zero[r] += int((rs.min() == 0) and (L.max() > 0))
    print(f"{len(confs)} configurations (density-1/2 tori <= {nmax} cells, the 12 kinds, the 14x14 violator)")
    for r in (1, 2, 3, 4):
        w = worst[r]
        print(f"  windows {2 * r + 1}x{2 * r + 1}: least room {w[0]:.0f} half-units ({w[1]}); largest charge {w[2]:.0f} ({w[3]}); "
              f"configurations with a charged cell and a room-free window: {zero[r]}")


if __name__ == '__main__':
    main(int(sys.argv[1]))
