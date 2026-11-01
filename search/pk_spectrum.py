"""Temporal spectrum of the optimal period-p pseudo-orbits on 3 x 3 blocks (companion of
pk_delsarte.py).  At the optimal dual tables g of the smoothed period-p LP (logs/pk_smooth_p.npy),
the Gibbs measure on closed walks, proportional to exp(beta * value), satisfies the consistency
conditions of a pseudo-measure (they are the stationarity conditions in g).  Its expected
spectral masses E[S_k + S_-k] of the origin's time series are -dF/dlambda for the penalty s<k>.
usage: python3 pk_spectrum.py p [beta]"""
import sys
import math
import numpy as np
import torch
from pk_delsarte import Solver, DEV


def main(p, beta):
    g = torch.tensor(np.load(f"logs/pk_smooth_{p}.npy"), dtype=torch.float32, device=DEV)
    out = {}
    for k in range(1, (p - 1) // 2 + 1):
        S = Solver(p, f"s{k}")
        lam = torch.zeros((), device=DEV, requires_grad=True)
        F = S.F(g, lam, beta)
        F.backward()
        out[k] = -float(lam.grad)
        if k == 1:
            Fval = float(F)
    S = Solver(p, "act")
    lam = torch.zeros((), device=DEV, requires_grad=True)
    F = S.F(g, lam, beta)
    F.backward()
    act = -float(lam.grad)
    print(f"p={p}, beta={beta}: F = {Fval:.6f}, expected activity {act:.5f}")
    tot = sum(out.values())
    for k, v in out.items():
        w = k / p
        print(f"  frequency +-{k}/{p} (distance {abs(0.5 - w):.3f} from 1/2): spectral mass {v:.5f}"
              f"  ({100 * v / tot:.1f}% of the non-zero frequencies)")
    chk = sum(2 * (1 - math.cos(2 * math.pi * k / p)) * v for k, v in out.items())
    print(f"  check: sum 2(1 - cos 2 pi k/p) S = {chk:.5f} vs activity {act:.5f}")


if __name__ == "__main__":
    p = int(sys.argv[1])
    beta = float(sys.argv[2]) if len(sys.argv) > 2 else 3000.0
    main(p, beta)
