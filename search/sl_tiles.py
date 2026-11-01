"""Positive entropy of the densest still lifes: two tiles A != B (m1 x m2, density 1/2 each) such
that EVERY arrangement of copies of A and B in the plane is a still life.  Every 3 x 3 window of
an arrangement lies in some 2 x 2 block of tiles, so it suffices that all 16 assignments of
{A, B} to a 2 x 2 block of tiles, on the 2m1 x 2m2 torus, are still lifes.  Then the number of
density-1/2 still lifes in an n x n box is at least 2^(n^2 / (m1 m2)): the maximal density is
attained by a family of positive entropy (unlike the unique E8 / Leech optima, and unlike the
FCC / HCP stackings, whose degeneracy is subextensive).
usage: python3 sl_tiles.py mmax"""
import sys
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType


def stable(c, nb):
    n = sum(nb)
    return (n in (2, 3)) if c else (n != 3)


BAD = [p for p in itertools.product((0, 1), repeat=9) if not stable(p[4], p[:4] + p[5:])]


def search(m1, m2):
    va = lambda i, j: 1 + i * m2 + j
    vb = lambda i, j: 1 + m1 * m2 + i * m2 + j
    top = 2 * m1 * m2
    s = Cadical153()
    seen = set()
    for combo in itertools.product((0, 1), repeat=4):
        def var(I, J):
            I %= 2 * m1; J %= 2 * m2
            t = combo[(I // m1) * 2 + (J // m2)]
            return (va if t == 0 else vb)(I % m1, J % m2)
        for I in range(2 * m1):
            for J in range(2 * m2):
                vs = tuple(var(I + di, J + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1))
                if vs in seen:
                    continue
                seen.add(vs)
                for p in BAD:
                    cl = [(-v if b else v) for v, b in zip(vs, p)]
                    if len(set(abs(x) for x in cl)) < len(cl):     # repeated variable
                        lits = {}
                        ok = True
                        for x in cl:
                            if -x in lits:
                                ok = False
                            lits[x] = 1
                        if not ok:
                            continue
                        cl = list(lits)
                    s.add_clause(cl)
    half = m1 * m2 // 2
    for vf in (va, vb):
        enc = CardEnc.equals([vf(i, j) for i in range(m1) for j in range(m2)], bound=half,
                             top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for cl in enc.clauses:
            s.add_clause(cl)
    # A != B
    d = []
    for i in range(m1):
        for j in range(m2):
            top += 1
            x, a, b = top, va(i, j), vb(i, j)
            s.add_clause([-x, a, b]); s.add_clause([-x, -a, -b])     # x -> a xor b
            d.append(x)
    s.add_clause(d)
    if s.solve():
        mdl = set(l for l in s.get_model() if l > 0)
        A = ["".join("o" if va(i, j) in mdl else "." for j in range(m2)) for i in range(m1)]
        B = ["".join("o" if vb(i, j) in mdl else "." for j in range(m2)) for i in range(m1)]
        return A, B
    return None


if __name__ == "__main__":
    mmax = int(sys.argv[1])
    for area in range(2, mmax * mmax + 1, 2):
        for m1 in range(1, mmax + 1):
            if area % m1 or area // m1 > mmax or area // m1 < m1:
                continue
            m2 = area // m1
            r = search(m1, m2)
            print(f"{m1}x{m2}: {'FOUND' if r else 'none'}", flush=True)
            if r:
                print("A:", *r[0], sep="\n  ")
                print("B:", *r[1], sep="\n  ")
                sys.exit(0)
