"""Structure of the glue crystals: lattice, space-time symmetry group, Fourier spectrum.

A crystal of the family (a, b) with period P along the word is a doubly periodic period-2 orbit
x_t(i, j) = w_t(phi(i, j)), phi(i, j) = b i - a j mod P, so its torus Z^2 / Lambda is the cyclic
group Z_P (Lambda = ker phi, index P, containing (a, b)).
  - Symmetries.  A symmetry is (g, tau, eps): g in the square's group D4, tau a translation, eps a
    time shift, with x_{t+eps}(g p + tau) = x_t(p).  It exists only if phi o g = m phi for a unit m
    of Z_P (g preserves Lambda), and then it is the affine map k -> m k + s of Z_P with
    w_{t+eps}(m k + s) = w_t(k).  So the space-time group is a subgroup of Aff(Z_P) x Z_2.
    A glide (g = 1, eps = 1) means F(x) is a translate of x.
  - Fourier.  The characters of Z_P are the plane waves exp(2 pi i xi phi(p) / P), whose 2-D
    wavevector is xi (b, -a) / P mod Z^2; the power spectrum of the centred words (both phases)
    shows which wavevectors carry the crystal.
  - Space-time census: dead cells, stator (live in both phases), rotor (live in one).
usage: python3 p2_crystal_structure.py [crystals.json]   (default: the article's figure data)"""
import json
import sys
from fractions import Fraction as F
import numpy as np

D4 = {"1": ((1, 0), (0, 1)), "r90": ((0, -1), (1, 0)), "r180": ((-1, 0), (0, -1)),
      "r270": ((0, 1), (-1, 0)), "mx": ((-1, 0), (0, 1)), "my": ((1, 0), (0, -1)),
      "md": ((0, 1), (1, 0)), "ma": ((0, -1), (-1, 0))}


def reduce_basis(u, v):
    """Lagrange-Gauss reduction (Euclidean)."""
    def n2(x):
        return x[0] * x[0] + x[1] * x[1]
    while True:
        if n2(u) > n2(v):
            u, v = v, u
        mu = round((u[0] * v[0] + u[1] * v[1]) / n2(u))
        if mu == 0:
            return u, v
        v = (v[0] - mu * u[0], v[1] - mu * u[1])


def bezout(a, b):
    """e with b e1 - a e2 = 1."""
    for e1 in range(-50, 51):
        for e2 in range(-50, 51):
            if b * e1 - a * e2 == 1:
                return e1, e2
    raise ValueError


def analyse(name, c):
    a, b = c["a"], c["b"]
    w = [np.array([int(ch) for ch in c["w0"]]), np.array([int(ch) for ch in c["w1"]])]
    P = len(w[0])
    e = bezout(a, b)
    u, v = reduce_basis((a, b), (P * e[0], P * e[1]))
    # symmetries
    sym = []
    k = np.arange(P)
    for gname, ((g11, g12), (g21, g22)) in D4.items():
        # phi(g p) = b (g11 i + g12 j) - a (g21 i + g22 j) = (b g11 - a g21) i + (b g12 - a g22) j
        ci, cj = (b * g11 - a * g21) % P, (b * g12 - a * g22) % P
        ms = [m for m in range(P) if (m * b - ci) % P == 0 and (-m * a - cj) % P == 0]
        for m in ms:
            for eps in (0, 1):
                for s in range(P):
                    idx = (m * k + s) % P
                    if all((w[(t + eps) % 2][idx] == w[t]).all() for t in (0, 1)):
                        sym.append((gname, m, s, eps))
    glide = [s for g, m, s, eps in sym if g == "1" and eps == 1]
    point = sorted({g for g, m, s, eps in sym if eps == 0})
    point_t = sorted({g for g, m, s, eps in sym if eps == 1})
    # census
    x0, x1 = w
    dead = int(((x0 == 0) & (x1 == 0)).sum())
    stator = int(((x0 == 1) & (x1 == 1)).sum())
    rotor = P - dead - stator
    # Fourier: power of both centred phases
    pw = sum(np.abs(np.fft.fft(wt - wt.mean())) ** 2 for wt in w)
    pw = pw / pw.sum()
    top = np.argsort(-pw)[:6]
    modes = []
    for xi in top:
        if xi > P // 2:
            continue
        q = [((xi * b) / P + 0.5) % 1 - 0.5, ((-xi * a) / P + 0.5) % 1 - 0.5]
        modes.append(f"xi={xi} q=({q[0]:+.3f},{q[1]:+.3f}) {pw[xi] * 2:.2f}")
    glue = sum(int(ch) for ch in c["glue"])
    live = int(x0.sum() + x1.sum())
    print(f"({a},{b}) P={P} kappa*=1/{c['kappa'][1]}: deficit {P - live}, glue {glue}/{2 * P}; "
          f"cells dead/stator/rotor {dead}/{stator}/{rotor}")
    print(f"   lattice: reduced basis {u}, {v}; |G| = {len(sym)}; glide s = {glide}; "
          f"point group {point}; with time shift {point_t}")
    print("   top modes: " + "; ".join(modes[:4]))
    return {"family": [a, b], "P": P, "basis": [u, v], "group": len(sym), "glide": glide,
            "point": point, "point_t": point_t, "census": [dead, stator, rotor]}


def main():
    f = sys.argv[1] if len(sys.argv) > 1 else "../paper/dangerous/figures/crystals.json"
    crys = json.load(open(f))
    for name, c in crys.items():
        analyse(name, c)


if __name__ == "__main__":
    main()
