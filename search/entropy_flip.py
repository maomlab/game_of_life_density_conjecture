"""Positive entropy with rotors by local flips (paper/height_functions_period2, q:rough(a); 2026-12-02).

Two period-2 configurations (A, B) and (A', B') of the P x Q torus that agree outside the window
W = [0, P-2) x [0, Q-2) and differ inside it, both with #S = #D (density 1/2) and both containing a rotor.
In the plane, the translates of W by the period lattice are at distance >= 2 from each other, so the
3 x 3 neighbourhood of a cell meets at most one of them, and each translate can be filled either way
independently: every one of these configurations is a period-2 configuration of density 1/2 with rotors in
every period block (so of exact period 2), and there are 2^(n^2/(PQ)) of them on an n x n box: entropy
>= log 2 / (PQ) per cell.  The window is the largest allowed (a smaller window only adds constraints), so
there is one SAT problem per (P, Q).  This is the special case of the free tiling of entropy_tiles.py by the
two P x Q fillings in which they agree on a border of width 2 (then the 16 arrangements on the 2P x 2Q torus
are valid as soon as the two fillings are); so it adds nothing to the tile searches at the areas they reached
(rotor in every tile: UNSAT through 42), but it is one torus instead of 16 and reaches larger areas.  Positive
control: the 4 x 7 still-life patches X, Y of entropy_tiles.py, one copy of Y in the 8 x 14 torus of X's, are
a solution at P x Q = 8 x 14 (checked with assumptions); no still-life solution exists below area 36 (NOROTOR=1, run stopped at 6 x 6).
NOROTOR=1: control (the still-life solutions of entropy_tiles.py must appear).
SHEAR=1: also the sheared tori Z^2 / <(P, 0), (s, Q)>, 0 <= s < P, all P, Q >= 3.
usage (from search/): [NOROTOR=1] [SHEAR=1] python3 entropy_flip.py [MAXAREA [MINAREA]]"""
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

from entropy_tiles import life


def build(P, Q, s=0):
    """Torus Z^2 / <(P, 0), (s, Q)> in (row, column) coordinates."""
    pool = IDPool()

    def red(i, j):
        b = j // Q
        return (i - b * s) % P, j - b * Q
    inW = lambda i, j: (lambda r: r[0] < P - 2 and r[1] < Q - 2)(red(i, j))

    def var(f, i, j, t):
        i, j = red(i, j)
        return pool.id(('x', f if inW(i, j) else 0, i, j, t))
    cl = set()
    for f in (0, 1):
        for i in range(P):
            for j in range(Q):
                if f == 1 and not any(inW(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1)):
                    continue                    # identical clause for both fillings
                nb = [(i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
                for t in (0, 1):
                    cv = var(f, i, j, t); nv = [var(f, p, q, t) for p, q in nb]; tv = var(f, i, j, 1 - t)
                    for mask in range(1 << 9):
                        c, n = mask & 1, bin(mask >> 1).count('1')
                        lits = [(-1 if c else 1) * cv] + [(-1 if (mask >> (k + 1)) & 1 else 1) * v
                                                          for k, v in enumerate(nv)]
                        lits.append((1 if life(c, n) else -1) * tv)
                        if any(-l in lits for l in lits):
                            continue
                        cl.add(tuple(sorted(set(lits))))
    cl = [list(c) for c in cl]
    norotor = os.environ.get('NOROTOR') == '1'
    for f in (0, 1):
        # #S = #D  <=>  sum over cells of (A + B) = P*Q
        lits = [var(f, i, j, t) for i in range(P) for j in range(Q) for t in (0, 1)]
        cl += CardEnc.equals(lits=lits, bound=P * Q, vpool=pool, encoding=EncType.seqcounter).clauses
        if not norotor:
            rot = []
            for i in range(P):
                for j in range(Q):
                    r = pool.id(('r', f, i, j)); x0, x1 = var(f, i, j, 0), var(f, i, j, 1)
                    cl += [[-r, x0, x1], [-r, -x0, -x1]]
                    rot.append(r)
            cl.append(rot)
    diff = []
    for i in range(P - 2):
        for j in range(Q - 2):
            for t in (0, 1):
                dv = pool.id(('d', i, j, t)); x0, x1 = var(0, i, j, t), var(1, i, j, t)
                cl += [[-dv, x0, x1], [-dv, -x0, -x1]]
                diff.append(dv)
    cl.append(diff)
    return cl, var


def picture(model, var, f, P, Q):
    m = set(l for l in model if l > 0)
    return ["".join("#" if var(f, i, j, 0) in m and var(f, i, j, 1) in m else
                    "." if var(f, i, j, 0) not in m and var(f, i, j, 1) not in m else
                    "a" if var(f, i, j, 0) in m else "b" for j in range(Q)) for i in range(P)]


def verify(model, var, P, Q, s=0, k=6, trials=20, seed=0):
    """Random arrangements of the two fillings over L / kL on the torus Z^2 / kL: period 2,
    density 1/2, rotors."""
    import numpy as np
    m = set(l for l in model if l > 0)
    T = [[np.array([[var(f, i, j, t) in m for j in range(Q)] for i in range(P)], dtype=np.int64)
          for t in (0, 1)] for f in (0, 1)]
    R, C, S = k * P, k * Q, k * s
    I, J = np.meshgrid(np.arange(R), np.arange(C), indexing='ij')
    b = J // Q; i1 = I - b * s; a = i1 // P

    def shift(X, di, dj):                       # Y[i, j] = X[(i, j) + (di, dj)] on Z^2 / <(R, 0), (S, C)>
        Y = np.roll(X, -di, 0)
        if dj == 1:
            Y = np.roll(Y, -1, 1); Y[:, -1] = np.roll(Y[:, -1], S)
        elif dj == -1:
            Y = np.roll(Y, 1, 1); Y[:, 0] = np.roll(Y[:, 0], -S)
        return Y

    def step(X):
        n = sum(shift(X, di, dj) for di in (-1, 0, 1) for dj in (-1, 0, 1)) - X
        return ((n == 3) | ((X == 1) & (n == 2))).astype(X.dtype)
    rng = np.random.default_rng(seed)
    for _ in range(trials):
        ch = rng.integers(2, size=(k, k))[a % k, b % k]
        A, B = (np.where(ch == 0, T[0][t][i1 % P, J % Q], T[1][t][i1 % P, J % Q]) for t in (0, 1))
        assert (step(A) == B).all() and (step(B) == A).all(), "not period 2"
        assert ((A & B).sum() == ((1 - A) & (1 - B)).sum()), "density != 1/2"
        assert os.environ.get('NOROTOR') == '1' or (A != B).any(), "no rotor"
    return True


def main(maxarea=100, minarea=0):
    t0 = time.time()
    shear = os.environ.get('SHEAR') == '1'
    sizes = sorted({(P, Q, s) for P in range(3, 13) for Q in range(3 if shear else P, 13)
                    for s in (range(P) if shear else (0,)) if minarea <= P * Q <= maxarea},
                   key=lambda t: (t[0] * t[1], t))
    for P, Q, s in sizes:
        cl, var = build(P, Q, s)
        with Cadical153(bootstrap_with=cl) as S:
            r = S.solve()
            print(f"{P} x {Q}{f' shear {s}' if shear else ''} (window {P - 2} x {Q - 2}): "
                  f"{'SAT' if r else 'UNSAT'} ({len(cl)} clauses, {time.time() - t0:.0f}s)", flush=True)
            if r:
                m = S.get_model()
                for row in zip(picture(m, var, 0, P, Q), picture(m, var, 1, P, Q)):
                    print("    " + "   ".join(row))
                verify(m, var, P, Q, s)
                print("  verified: 20 random arrangements over 36 period blocks simulate correctly")
                print(f"  => entropy >= log 2 / {P * Q} = {0.693147 / (P * Q):.4f} per cell", flush=True)
                return P, Q, s, m, var


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 100, int(sys.argv[2]) if len(sys.argv) > 2 else 0)
