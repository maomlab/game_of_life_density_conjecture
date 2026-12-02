"""A density-1/2 torus whose flux polygon is a point? (paper/height_functions_period2, q:point;
2026-12-02).

By thm:frozen, P(sigma) is a point only if saturated orientations cross curves of two non-parallel
classes in one direction only, which happens when there are tight wrapping annuli in both
directions.  Search directly for the simplest ones: on the R x C torus, a period-2 configuration
with #S = #D, a band of w full columns with #S - #D = R (charge = half its boundary of 2R edges),
and a band of h full rows with #S - #D = C.  Every solution is checked by the flux LPs (hb_flux):
a point iff both ranges are degenerate.
usage (from search/): python3 hb_flux_point_sat.py [MAXCELLS]"""
import sys
import time
import numpy as np
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

from entropy_tiles import life
import hb_flux as HF


def build(R, C, w, h):
    # h = 0: no row band (control)
    pool = IDPool()
    x = {(i, j, t): pool.id(('x', i, j, t)) for i in range(R) for j in range(C) for t in (0, 1)}
    cl = set()
    for i in range(R):
        for j in range(C):
            nb = [((i + di) % R, (j + dj) % C) for di in (-1, 0, 1) for dj in (-1, 0, 1) if di or dj]
            for t in (0, 1):
                cv = x[(i, j, t)]; nv = [x[(p, q, t)] for p, q in nb]; tv = x[(i, j, 1 - t)]
                for mask in range(1 << 9):
                    c, n = mask & 1, bin(mask >> 1).count('1')
                    lits = [(-1 if c else 1) * cv] + [(-1 if (mask >> (k + 1)) & 1 else 1) * v for k, v in enumerate(nv)]
                    lits.append((-1 if life(c, n) == 0 else 1) * tv)      # the next state Life gives
                    if any(-l in lits for l in lits):
                        continue
                    cl.add(tuple(sorted(set(lits))))
    cl = [list(c) for c in cl]
    s, d = {}, {}
    for i in range(R):
        for j in range(C):
            a, b = x[(i, j, 0)], x[(i, j, 1)]
            s[i, j] = pool.id(('s', i, j)); d[i, j] = pool.id(('d', i, j))
            cl += [[-s[i, j], a], [-s[i, j], b], [s[i, j], -a, -b]]
            cl += [[-d[i, j], -a], [-d[i, j], -b], [d[i, j], a, b]]

    def charge_eq(cells, value):           # sum s - sum d = value  <=>  sum s + sum (not d) = value + |cells|
        lits = [s[c] for c in cells] + [-d[c] for c in cells]
        return CardEnc.equals(lits=lits, bound=value + len(cells), vpool=pool, encoding=EncType.seqcounter).clauses
    allc = [(i, j) for i in range(R) for j in range(C)]
    cl += charge_eq(allc, 0)
    cl += charge_eq([(i, j) for i in range(R) for j in range(w)], R)
    if h:
        cl += charge_eq([(i, j) for i in range(h) for j in range(C)], C)
    return cl, x


def step(X):
    n = sum(np.roll(np.roll(X, di, 0), dj, 1) for di in (-1, 0, 1) for dj in (-1, 0, 1)) - X
    return ((n == 3) | ((X == 1) & (n == 2))).astype(X.dtype)


def check(A, B):
    assert (step(A) == B).all() and (step(B) == A).all(), "not a period-2 configuration"
    M, rhs, fv, fh, R, C, head, tail = HF.model(A.astype(np.int64), B.astype(np.int64))
    rv = HF.lp_range(M, rhs, fv); rh = HF.lp_range(M, rhs, fh)
    return rv, rh


def main(maxcells=144):
    t0 = time.time()
    for N in range(16, maxcells + 1):
        for R in range(4, N):
            if N % R or N // R < R:
                continue
            C = N // R
            for w in range(1, C):
                for h in range(1, R):
                    cl, x = build(R, C, w, h)
                    with Cadical153(bootstrap_with=cl) as S:
                        if not S.solve():
                            continue
                        m = set(l for l in S.get_model() if l > 0)
                        A = np.array([[x[(i, j, 0)] in m for j in range(C)] for i in range(R)], dtype=np.uint8)
                        B = np.array([[x[(i, j, 1)] in m for j in range(C)] for i in range(R)], dtype=np.uint8)
                        rv, rh = check(A, B)
                        pt = rv is not None and rh is not None and rv[1] - rv[0] < 1e-7 and rh[1] - rh[0] < 1e-7
                        print(f"{R} x {C}, column band {w}, row band {h}: SAT; Fv range {rv}, Fh range {rh}"
                              f"{'  => POINT' if pt else ''} ({time.time() - t0:.0f}s)", flush=True)
                        for i in range(R):
                            print("    " + "".join("S" if A[i, j] and B[i, j] else "." if not A[i, j] and not B[i, j]
                                                   else "a" if A[i, j] else "b" for j in range(C)), flush=True)
                        if pt:
                            np.savez_compressed(f"logs/flux_point_sat_{R}x{C}.npz", A=A, B=B)
                            return A, B
        print(f"N = {N} done ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 144)
