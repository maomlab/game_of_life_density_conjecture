"""Defect search over every density-1/2 background found by the torus enumeration.

By Proposition 5.4 of the paper, a positive-excess defect in any spatially periodic background
of density 1/2 gives a counterexample to the oscillator density conjecture.  This script reads
the HALF lines printed by `DUMP_HALF=1 run_all.py` (cycles of average density exactly 1/2),
removes duplicates up to translation, rotation, reflection and time shift, and runs the SAT
defect search of `defect_sat.py` in each distinct background.

Every configuration on the torus Z^2/<(a,0),(s,b)> is periodic under N Z x N Z (N = ab),
so backgrounds are stored as N x N arrays with wrap-around.
usage: bg_defects.py LOG [LOG ...] --M 8 --mult 1,2 --timeout 120"""
import argparse
import re
import time
import numpy as np
import defect_sat


def torus_to_square(a, b, s, state):
    """N x N array (rows y, columns x) of the configuration on <(a,0),(s,b)>."""
    N = a * b
    g = np.zeros((N, N), dtype=np.uint8)
    for Y in range(N):
        q, j = divmod(Y, b)
        for X in range(N):
            i = (X - q * s) % a
            g[Y, X] = (state >> (i + a * j)) & 1
    return g


def step(g):
    n = sum(np.roll(np.roll(g, dy, 0), dx, 1)
            for dy in (-1, 0, 1) for dx in (-1, 0, 1) if (dy, dx) != (0, 0))
    return ((n == 3) | ((g == 1) & (n == 2))).astype(np.uint8)


def orbit(g):
    out = [g]
    while True:
        h = step(out[-1])
        if np.array_equal(h, out[0]):
            return out
        out.append(h)


# codes of 4x4 windows, and their images under the 8 symmetries of the square
_IDX = np.arange(16).reshape(4, 4)
_SYMS = [np.rot90(_IDX, k) for k in range(4)] + [np.rot90(_IDX.T, k) for k in range(4)]
_CODES = np.arange(1 << 16, dtype=np.uint32)
_BITS = (_CODES[:, None] >> np.arange(16)) & 1
_PERM = [(_BITS[:, m.ravel()] << np.arange(16)).sum(1).astype(np.uint32) for m in _SYMS]


def window_codes(g):
    c = np.zeros(g.shape, dtype=np.uint32)
    for y in range(4):
        for x in range(4):
            c |= np.roll(np.roll(g, -y, 0), -x, 1).astype(np.uint32) << (4 * y + x)
    return c.ravel()


def key(phases):
    """Invariant under translation, the 8 symmetries, time shift and the choice of torus (window
    frequencies, i.e. counts of 4x4 windows per phase divided by their gcd, so that the same
    infinite configuration on a torus and on a larger torus gets the same key).  Distinct
    backgrounds could in principle share a key."""
    import math
    codes = [window_codes(g) for g in phases]
    best = None
    for perm in _PERM:
        parts = []
        for c in codes:
            u, n = np.unique(perm[c], return_counts=True)
            g = math.gcd(*n.tolist())
            parts.append(tuple(u.tolist() + (n // g).tolist()))
        k = tuple(sorted(parts))
        best = k if best is None or k < best else best
    return (len(phases), best)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("logs", nargs="+")
    ap.add_argument("--M", type=int, default=8)
    ap.add_argument("--mult", default="1,2")
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--maxN", type=int, default=32)
    args = ap.parse_args()
    seen, bgs = set(), []
    for path in args.logs:
        for line in open(path):
            m = re.match(r"HALF a=(\d+) b=(\d+) s=(\d+) p=(\d+) state=(\d+)", line)
            if not m:
                continue
            a, b, s, p, st = map(int, m.groups())
            if a * b > args.maxN:
                continue
            ph = orbit(torus_to_square(a, b, s, st))
            assert len(ph) == p and 2 * sum(int(g.sum()) for g in ph) == p * a * b * a * b
            k = key(ph)
            if k in seen:
                continue
            seen.add(k)
            bgs.append(((a, b, s, st), ph))
    print(f"# {len(bgs)} distinct density-1/2 backgrounds", flush=True)
    mults = [int(x) for x in args.mult.split(",")]
    for (a, b, s, st), ph in bgs:
        N, pA = a * b, len(ph)
        A = (lambda ph, N, pA: lambda t, i, j: int(ph[t % pA][j % N, i % N]))(ph, N, pA)
        defect_sat.BG["torus"] = (A, pA)
        for mult in mults:
            p = pA * mult
            t0 = time.time()
            res, dt, grid = defect_sat.run("torus", args.M, p, args.timeout)
            print(f"bg a={a} b={b} s={s} state={st} pA={pA} M={args.M} p={p}: {res} ({dt:.1f}s)",
                  flush=True)
            if grid:
                for t, g in enumerate(grid):
                    print(f"t={t}")
                    for row in g:
                        print("".join("#" if c else "." for c in row))


if __name__ == "__main__":
    main()
