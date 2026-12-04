"""Density-1/2 configurations on tori by SAT, with density 1/2 as a *local* constraint (ROADMAP 0.4).

`torus_sat.py` asked for #S >= #D by a global cardinality constraint and failed its controls.  Here
density exactly 1/2 is encoded locally: orient every grid edge of the torus so that each stator has
in-degree exactly 1, each rotor exactly 2 and each dead cell exactly 3.  The in-degrees sum to the
number of edges, 2N, so #S + 2#R + 3#D = 2(#S + #R + #D), that is #S = #D: every solution has
density exactly 1/2 (soundness, no assumption).  Conversely a density-1/2 torus configuration that
satisfies HB has such an orientation (Hakimi; HB holds on every torus checked), so in practice no
solution is lost.  These are the saturated orientations of the height-function note.

On the torus with rows 0..R-1, columns 0..C-1 and (r, c) ~ (r, c + C) ~ (r + R, c + SHEAR), look for
a period-2 configuration with a saturated orientation and
  default:            a pair window outside the allowed set ALLOWED (default A3) at cell (0, 0);
  CLASS=0x09d4e:      a window of that class at (0, 0) (ROADMAP 0.4, OS q:09d4e);
  CODE=0x...:         exactly that window code at (0, 0) (fastest; loop over a class's members).
UNSAT is exact for that torus (modulo HB on it, which is checked separately for small tori).
  usage (from search/): [ALLOWED=A3 | CLASS=0x.. | CODE=0x..] [SHEAR=s] timeout SEC python3 torus_sat_orient.py RxC ..."""
import os
import sys
import time
from pysat.solvers import Cadical153
from pysat.formula import IDPool

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))


def life(c, n):
    return int(n == 3 or (c and n == 2))


def search(R, C, shear=0, allowed_name='A3', klass=None, timeout=None, code=None):
    pool = IDPool()

    def cell(r, c):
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
    # edge variables: h(r, c) between (r, c) and (r, c+1), true = points into (r, c+1);
    #                 v(r, c) between (r, c) and (r+1, c), true = points into (r+1, c)
    h = {(r, c): pool.id(('h', r, c)) for r in range(R) for c in range(C)}
    vv = {(r, c): pool.id(('v', r, c)) for r in range(R) for c in range(C)}
    H = lambda r, c: h[cell(r, c)]
    V = lambda r, c: vv[cell(r, c)]
    for r in range(R):
        for c in range(C):
            ins = [H(r, c - 1), -H(r, c), V(r - 1, c), -V(r, c)]      # literals "edge points into (r, c)"
            a, b = X(r, c, 0), X(r, c, 1)
            for st in range(4):
                A_, B_ = st & 1, st >> 1
                cap = 1 if A_ and B_ else 3 if not A_ and not B_ else 2
                pre = [-a if A_ else a, -b if B_ else b]
                for m in range(16):
                    if bin(m).count('1') != cap:
                        cl.append(pre + [-ins[k] if (m >> k) & 1 else ins[k] for k in range(4)])
    # bit n = (i + 1) + 3 (j + 1) + 9 t: column offset i, row offset j
    bits = [X(j, i, t) for t in (0, 1) for j in (-1, 0, 1) for i in (-1, 0, 1)]
    assume = []
    if code is not None:                            # one exact window code at (0, 0), as assumptions
        assume = [bits[n] if (code >> n) & 1 else -bits[n] for n in range(18)]
    elif klass is not None:
        from gol_density import pairwin
        codes = [int(k) for k in pairwin.class_members([klass])]
        sel = [pool.id(('sel', k)) for k in codes]
        cl.append(sel)
        for s_, code in zip(sel, codes):
            for n in range(18):
                cl.append([-s_, bits[n] if (code >> n) & 1 else -bits[n]])
    else:
        from gol_density import allowed
        ok = allowed.allowed_table(allowed_name)
        for code in map(int, ok.nonzero()[0]):
            cl.append([-bits[n] if (code >> n) & 1 else bits[n] for n in range(18)])
    s = Cadical153(bootstrap_with=cl)
    t0 = time.time()
    res = s.solve(assumptions=assume)
    out = None
    if res:
        mdl = set(l for l in s.get_model() if l > 0)
        A = [[int(x[(r, c, 0)] in mdl) for c in range(C)] for r in range(R)]
        B = [[int(x[(r, c, 1)] in mdl) for c in range(C)] for r in range(R)]
        out = (A, B)
    return res, time.time() - t0, out


def check(A, B, R, C, shear):
    """Independent check: Life both ways on the sheared torus, and #S = #D."""
    def at(M, r, c):
        q, r0 = divmod(r, R)
        return M[r0][(c - q * shear) % C]
    for r in range(R):
        for c in range(C):
            for M, N in ((A, B), (B, A)):
                n = sum(at(M, r + dr, c + dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1) if dr or dc)
                if life(M[r][c], n) != N[r][c]:
                    return False
    ns = sum(a & b for ra, rb in zip(A, B) for a, b in zip(ra, rb))
    nd = sum((1 - a) & (1 - b) for ra, rb in zip(A, B) for a, b in zip(ra, rb))
    return ns == nd


if __name__ == '__main__':
    shear = int(os.environ.get('SHEAR', 0))
    name = os.environ.get('ALLOWED', 'A3')
    klass = int(os.environ['CLASS'], 16) if os.environ.get('CLASS') else None
    code = int(os.environ['CODE'], 16) if os.environ.get('CODE') else None
    what = (f'window {code:#07x} at (0, 0)' if code is not None else
            f'class {klass:#07x} at (0, 0)' if klass is not None else f'a window outside {name}')
    for spec in sys.argv[1:]:
        R, C = map(int, spec.split('x'))
        res, dt, out = search(R, C, shear, name, klass, None, code)
        tag = 'FOUND' if res else 'none (UNSAT)' if res is False else 'TIMEOUT'
        print(f"torus {R} x {C} shear {shear} ({R * C} cells): {tag}: density 1/2 with {what} ({dt:.1f}s)", flush=True)
        if res:
            A, B = out
            print(f"    independent check (Life both ways, #S = #D): {check(A, B, R, C, shear)}")
            for ra, rb in zip(A, B):
                print("   ", ''.join('S' if a and b else '.' if not a and not b else 'a' if a else 'b'
                                    for a, b in zip(ra, rb)))
