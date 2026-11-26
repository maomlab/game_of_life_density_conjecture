"""Closure and counterexample tests on tori beyond exhaustive reach, by SAT (ROADMAP, 2026-11-25).

On the torus with rows 0..R-1, columns 0..C-1 and the identifications (r, c) ~ (r, c + C) ~
(r + R, c + SHEAR), look for a period-2 configuration (Life in both directions at every cell) with
  default:      #S >= #D (density >= 1/2) and a pair window outside the allowed set ALLOWED (default
                A3) at cell (0, 0): a new genuine class, or a counterexample;
  POSITIVE=1:   #S > #D (density > 1/2): a counterexample to the period-2 conjecture.
UNSAT is exact for that torus.  The exhaustive closure tests stop at 50 cells; this was meant to reach a few
hundred.  Status 2026-11-25: too slow (the controls do not finish; see the research log).
  usage (from search/): [ALLOWED=A3] [POSITIVE=1] [SHEAR=s] python3 torus_sat.py RxC [RxC ...]"""
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))


def life(c, n):
    return int(n == 3 or (c and n == 2))


def search(R, C, shear=0, positive=False, allowed_name='A3'):
    pool = IDPool()

    def cell(r, c):                                 # canonical representative on the torus
        q, r0 = divmod(r, R)
        return r0, (c - q * shear) % C

    x = {(r, c, t): pool.id(('x', r, c, t)) for r in range(R) for c in range(C) for t in (0, 1)}
    X = lambda r, c, t: x[cell(r, c) + (t,)]
    cl = []
    for r in range(R):
        for c in range(C):
            nb = [(r + dr, c + dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1) if dr or dc]
            for t in (0, 1):
                for mask in range(1 << 9):
                    v, m = mask & 1, bin(mask >> 1).count('1')
                    for nxt in (0, 1):
                        if life(v, m) != nxt:
                            lits = [(-1 if v else 1) * X(r, c, t)]
                            lits += [(-1 if (mask >> (k + 1)) & 1 else 1) * X(a, b, t) for k, (a, b) in enumerate(nb)]
                            lits.append((-1 if nxt else 1) * X(r, c, 1 - t))
                            cl.append(lits)
    S = {(r, c): pool.id(('s', r, c)) for r in range(R) for c in range(C)}
    D = {(r, c): pool.id(('d', r, c)) for r in range(R) for c in range(C)}
    for v in S:
        a, b = x[v + (0,)], x[v + (1,)]
        cl += [[-S[v], a], [-S[v], b], [S[v], -a, -b], [D[v], a, b], [-D[v], -a], [-D[v], -b]]
    N = R * C
    # #S - #D >= 1 (positive) or >= 0  <=>  sum(not S) + sum(D) <= N - 1 or N
    card = CardEnc.atmost(lits=[-s for s in S.values()] + list(D.values()), bound=N - (1 if positive else 0),
                          vpool=pool, encoding=EncType.seqcounter)
    cl += card.clauses
    if not positive:                                # the window at (0, 0) is outside the allowed set
        from gol_density import allowed
        ok = allowed.allowed_table(allowed_name)
        # bit (i, j, t): column offset i, row offset j, generation t (pairwin.bit_index)
        bits = [X(j, i, t) for t in (0, 1) for j in (-1, 0, 1) for i in (-1, 0, 1)]
        for code in map(int, ok.nonzero()[0]):
            cl.append([-bits[n] if (code >> n) & 1 else bits[n] for n in range(18)])
    s = Cadical153(bootstrap_with=cl)
    t0 = time.time()
    res = s.solve()
    out = None
    if res:
        mdl = set(l for l in s.get_model() if l > 0)
        A = [[int(x[(r, c, 0)] in mdl) for c in range(C)] for r in range(R)]
        B = [[int(x[(r, c, 1)] in mdl) for c in range(C)] for r in range(R)]
        out = (A, B)
    return res, time.time() - t0, out


if __name__ == '__main__':
    shear = int(os.environ.get('SHEAR', 0))
    positive = bool(os.environ.get('POSITIVE'))
    name = os.environ.get('ALLOWED', 'A3')
    for spec in sys.argv[1:]:
        R, C = map(int, spec.split('x'))
        res, dt, out = search(R, C, shear, positive, name)
        what = 'density > 1/2' if positive else f'density >= 1/2 with a window outside {name}'
        print(f"torus {R} x {C} shear {shear}: {'FOUND' if res else 'none'}: {what} ({dt:.1f}s)", flush=True)
        if res:
            A, B = out
            ns = sum(a & b for ra, rb in zip(A, B) for a, b in zip(ra, rb))
            nd = sum((1 - a) & (1 - b) for ra, rb in zip(A, B) for a, b in zip(ra, rb))
            print(f"    #S = {ns}, #D = {nd}")
            for ra, rb in zip(A, B):
                print("   ", ''.join('S' if a and b else '.' if not a and not b else 'a' if a else 'b'
                                    for a, b in zip(ra, rb)))
