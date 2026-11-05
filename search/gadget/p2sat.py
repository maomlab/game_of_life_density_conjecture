"""Paired-state Life on finite regions: the exact model for gadgets (ROADMAP U1).

A period-2 configuration is a pair (A, B) of binary configurations with Life(A) = B and Life(B) = A
(still lifes have A = B).  Cells are (x, y) with phase t in {0, 1}; patterns are numpy arrays
P[t, y, x].  `Model` holds one Boolean per free cell-phase and treats fixed cells as constants:
  m = Model(); m.free(cells); m.fix(t, x, y, v) / m.fix_background(G, cells)
  m.constrain(centers)       both Life equations at each center (its 3x3 neighbourhood must be
                             free or fixed), with the 190-clause encoding of out = Life(nbhd)
  m.solve(assume)            assume: dict (t, x, y) -> 0/1 (pins as assumptions, so one solver
                             serves many pins); m.pattern(cells) reads the model
  m.relation(ports)          every realized tuple of port values (projected enumeration)
Proof logging (PROOF=1 in the environment, or Model(proof=True)) records a DRUP proof for UNSAT
answers; drup_check.c checks it against m.cnf().  `check_torus` and `check_patch` verify a
pattern with plain numpy Life, independent of the encoding.

Geometry helpers: Q(R) is the square [-R, R]^2; ring(R1, R2) the cells of Q(R2) outside Q(R1);
pair windows (18-bit codes, bit t*9 + 3*(dy+1) + (dx+1), the PAIR order of p2_family_core)
convert with window_pattern / pattern_window.
"""
import itertools
import os
import numpy as np
from pysat.solvers import Cadical195

NB8 = [(dx, dy) for dy in (-1, 0, 1) for dx in (-1, 0, 1) if dx or dy]


def life_np(a):
    """One Life step on a torus (numpy, independent of the SAT encoding)."""
    n = sum(np.roll(np.roll(a, dy, 0), dx, 1) for dx, dy in NB8)
    return ((n == 3) | ((a == 1) & (n == 2))).astype(np.uint8)


def check_torus(P):
    """P[t, y, x] on a torus: Life(P0) = P1 and Life(P1) = P0."""
    return bool((life_np(P[0]) == P[1]).all() and (life_np(P[1]) == P[0]).all())


def check_patch(P, margin=1):
    """Both equations at every cell at least `margin` (>= 1) from the edge of the array."""
    ok = True
    for t in (0, 1):
        n = sum(np.roll(np.roll(P[t], dy, 0), dx, 1) for dx, dy in NB8)
        nxt = ((n == 3) | ((P[t] == 1) & (n == 2))).astype(np.uint8)
        sl = (slice(margin, P.shape[1] - margin), slice(margin, P.shape[2] - margin))
        ok &= bool((nxt[sl] == P[1 - t][sl]).all())
    return ok


def Q(R, cx=0, cy=0):
    return {(x, y) for x in range(cx - R, cx + R + 1) for y in range(cy - R, cy + R + 1)}


def ring(R1, R2):
    return Q(R2) - Q(R1)


def window_pattern(code):
    P = np.zeros((2, 3, 3), dtype=np.uint8)
    for t in (0, 1):
        for j in range(3):
            for i in range(3):
                P[t, j, i] = (code >> (t * 9 + 3 * j + i)) & 1
    return P


def pattern_window(P):
    return sum(int(P[t, j, i]) << (t * 9 + 3 * j + i) for t in (0, 1) for j in range(3) for i in range(3))


def life_clauses(n, c, o):
    """CNF of o = Life(c, n) for literals n[0..7] (neighbours), c (centre), o (next state):
    >= 4 live -> dead (70), <= 1 live -> dead (8), exactly 3 -> live (56), exactly 2 -> o = c (56)."""
    out = []
    idx = range(8)
    for S in itertools.combinations(idx, 4):
        out.append([-n[i] for i in S] + [-o])
    for S in itertools.combinations(idx, 7):
        out.append([n[i] for i in S] + [-o])
    for S in itertools.combinations(idx, 3):
        out.append([-n[i] for i in S] + [n[i] for i in idx if i not in S] + [o])
    for S in itertools.combinations(idx, 2):
        rest = [n[i] for i in idx if i not in S]
        out.append([-n[i] for i in S] + rest + [-c, o])
        out.append([-n[i] for i in S] + rest + [c, -o])
    return out


TRUE, FALSE = 'T', 'F'
TEMPLATE = life_clauses(list(range(1, 9)), 9, 10)      # literals 1..8 neighbours, 9 centre, 10 next


class Model:
    def __init__(self, proof=None):
        self.var = {}          # (t, x, y) -> SAT variable
        self.const = {}        # (t, x, y) -> 0/1
        self.clauses = []
        self.unsat = False     # a clause became empty after substituting constants
        self.proof = bool(int(os.environ.get('PROOF', '0'))) if proof is None else proof
        self.solver = None
        self.nv = 0            # SAT variables used (cells and activation literals)

    def free(self, cells):
        for (x, y) in cells:
            for t in (0, 1):
                if (t, x, y) not in self.var and (t, x, y) not in self.const:
                    self.nv += 1
                    self.var[(t, x, y)] = self.nv

    def fix(self, t, x, y, v):
        assert (t, x, y) not in self.var, (t, x, y)
        self.const[(t, x, y)] = int(v)

    def fix_background(self, G, cells, ox=0, oy=0):
        """Cells (x, y) get the periodic background G[t, (y + oy) % qy, (x + ox) % qx]."""
        _, qy, qx = G.shape
        for (x, y) in cells:
            for t in (0, 1):
                self.fix(t, x, y, G[t, (y + oy) % qy, (x + ox) % qx])

    def lit(self, t, x, y):
        k = (t, x, y)
        if k in self.var:
            return self.var[k]
        if k in self.const:
            return TRUE if self.const[k] else FALSE
        raise KeyError(f"cell {k} is neither free nor fixed")

    def add(self, cl):
        out = []
        for l in cl:
            if l == TRUE or l == ('neg', FALSE):
                return
            if l == FALSE or l == ('neg', TRUE):
                continue
            out.append(l)
        if not out:
            self.unsat = True
        self.clauses.append(out)
        if self.solver is not None and out:
            self.solver.add_clause(out)

    def constrain(self, centers):
        neg = lambda l: ('neg', l) if l in (TRUE, FALSE) else -l
        for (x, y) in centers:
            for t in (0, 1):
                n = [self.lit(t, x + dx, y + dy) for dx, dy in NB8]
                c, o = self.lit(t, x, y), self.lit(1 - t, x, y)
                # TEMPLATE with symbolic negation (constants are substituted in add)
                for cl in TEMPLATE:
                    sub = []
                    for l in cl:
                        a = abs(l)
                        base = n[a - 1] if a <= 8 else (c if a == 9 else o)
                        sub.append(base if l > 0 else neg(base))
                    self.add(sub)

    def cnf(self):
        return [c for c in self.clauses if c]

    def _solver(self):
        if self.solver is None:
            self.solver = Cadical195(bootstrap_with=self.cnf(), with_proof=self.proof)
        return self.solver

    def assumptions(self, assume):
        out = []
        for (t, x, y), v in assume.items():
            k = (t, x, y)
            if k in self.const:
                if self.const[k] != v:
                    return None            # contradicts a fixed cell
                continue
            out.append(self.var[k] if v else -self.var[k])
        return out

    def solve(self, assume=None):
        if self.unsat:
            return False
        a = self.assumptions(assume or {})
        if a is None:
            return False
        return self._solver().solve(assumptions=a)

    def value(self, t, x, y):
        k = (t, x, y)
        if k in self.const:
            return self.const[k]
        return int(self._solver().get_model()[self.var[k] - 1] > 0)

    def pattern(self, x0, x1, y0, y1):
        """The model on [x0, x1] x [y0, y1] (inclusive) as P[t, y - y0, x - x0]."""
        P = np.zeros((2, y1 - y0 + 1, x1 - x0 + 1), dtype=np.uint8)
        m = self._solver().get_model()
        for t in (0, 1):
            for y in range(y0, y1 + 1):
                for x in range(x0, x1 + 1):
                    k = (t, x, y)
                    P[t, y - y0, x - x0] = self.const[k] if k in self.const else int(m[self.var[k] - 1] > 0)
        return P

    def relation(self, ports, assume=None, limit=1 << 16):
        """All tuples of port values (ports: list of (t, x, y)) realized by some model."""
        S = self._solver()
        base = self.assumptions(assume or {})
        if self.unsat or base is None:
            return set()
        lits = [self.lit(*p) for p in ports]
        free = [l for l in lits if l not in (TRUE, FALSE)]
        out = set()
        self.nv += 1
        act = self.nv                                      # fresh activation variable
        while len(out) < limit and S.solve(assumptions=base + [act]):
            m = S.get_model()
            tup = tuple(1 if l == TRUE else 0 if l == FALSE else int(m[l - 1] > 0) for l in lits)
            out.add(tup)
            S.add_clause([-act] + [(-l if m[l - 1] > 0 else l) for l in free])
            if not free:
                break
        S.add_clause([-act])
        return out

    def get_proof(self):
        return self._solver().get_proof()

    def close(self):
        if self.solver is not None:
            self.solver.delete()
            self.solver = None


# --- backgrounds: G[t, y, x], periodic; each is checked to be a period-2 configuration ---------
def bg(rows0, rows1=None):
    P0 = np.array([[int(c == '#') for c in r] for r in rows0], dtype=np.uint8)
    P1 = P0 if rows1 is None else np.array([[int(c == '#') for c in r] for r in rows1], dtype=np.uint8)
    G = np.stack([P0, P1])
    big = np.tile(G, (1, 3, 3))
    assert check_torus(big), "background is not a period-2 configuration"
    return G


BACKGROUNDS = {
    'dead': bg(['.']),
    'vstripes': bg(['#.']),                 # live columns at even x: density 1/2 still life
    'hstripes': bg(['#', '.']),             # live rows at even y
    'dvstripes': bg(['##..'], ['..##']),    # double stripes: complementary period-2 oscillator
    'dhstripes': bg(['#', '#', '.', '.'], ['.', '.', '#', '#']),
}
