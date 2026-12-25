"""Open strips and regular (finite-state) certificates (ROADMAP Programme I; OS = paper/period2_open_strips).

An *open strip of width w* is the column set {1..w} with the period-2 rule imposed there and the two
side columns 0 and w+1 free.  A row transition is read column by column: a *column letter* is the
3 x 1 block of rows (i-1, i, i+1) in both generations, 6 bits,

    bit (r + 1) + 3 t      (row offset r in {-1, 0, 1}, generation t),

and the transition is valid if the pair window (pairwin encoding) at every interior column lies in
a given set W of codes (the admissible codes for the full problem, an allowed set for a sector).
Restrictions of plane configurations are valid, so every bound below holds in the plane.

A *skeleton* is a deterministic automaton over the 16 *row-pair letters* (the 2 x 1 block of two
consecutive rows in both generations, bit (r) + 2 t for r in {0, 1}), started at the left side column.
A *regular potential* is P(u) = sum_j phi(k_j, u_j) + psi(k_{w+2}) on the run k of the skeleton over
the row pair u.  It is a certificate with slack eta and level C if, for every width w and every
valid transition u -> u',

    P(u') >= P(u) + sum_{interior j} (chi_j - eta) - C,         chi = +1 (stator), -1 (dead), 0,

which gives lambda(w) <= eta w + C and hence density <= 1/2 + eta / 2 in the plane (OS thm:stripbound);
eta = 0 proves the conjecture (on the sector).  For a fixed skeleton the best eta is one finite LP on
the product of the window automaton with two copies of the skeleton (OS prop:LP): vertices are
(last two column letters, k, k') and the LP asks for a potential h with h(t) - h(s) <= weight on every
edge, h(start) = 0, h(terminal) >= -C.  Its dual is a *skeleton fake*: a circulation on product edges
with mean excess eta, whose (skeleton state, row-pair letter) statistics agree on the top and the
bottom row pair.
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

from . import allowed, pairwin


# ----------------------------------------------------------------------------------------------
# letters and windows

def window_letters(code: int) -> tuple[int, int, int]:
    """Split a pair-window code into its left, middle and right column letters."""
    out = []
    for i in (-1, 0, 1):
        d = 0
        for r in (-1, 0, 1):
            for t in (0, 1):
                if (code >> pairwin.bit_index(i, r, t)) & 1:
                    d |= 1 << ((r + 1) + 3 * t)
        out.append(d)
    return tuple(out)


def top(d: int) -> int:
    """Row-pair letter of rows (i-1, i) of a column letter."""
    return sum(((d >> ((r + 1) + 3 * t)) & 1) << ((r + 1) + 2 * t) for r in (-1, 0) for t in (0, 1))


def bot(d: int) -> int:
    """Row-pair letter of rows (i, i+1) of a column letter."""
    return sum(((d >> ((r + 1) + 3 * t)) & 1) << (r + 2 * t) for r in (0, 1) for t in (0, 1))


def chi_of_letter(d: int) -> int:
    """Excess of the middle cell of a column letter: +1 stator, -1 dead, 0 rotor."""
    a, b = (d >> 1) & 1, (d >> 4) & 1
    return 1 if a and b else -1 if not a and not b else 0


def window_set(name: str = "full", extra_classes=()) -> np.ndarray:
    """Codes allowed at interior columns: 'full' = all admissible codes, an allowed-set name, or
    'classes:PATH' = the admissible codes of the classes listed in a JSON file (representatives)."""
    if name.startswith("classes:"):
        import json
        reps = json.load(open(name.split(":", 1)[1]))
        mem = pairwin.class_members([int(r) for r in reps])
        return np.intersect1d(mem, np.flatnonzero(pairwin.admissible_table()))
    if name == "full":
        tab = pairwin.admissible_table()
    else:
        tab = allowed.allowed_table(name, extra_classes=extra_classes)
    return np.flatnonzero(tab)


# ----------------------------------------------------------------------------------------------
# skeletons

DEAD = ("dead",)        # absorbing reject state of a skeleton: transitions into it are not constrained


class Skeleton:
    """Deterministic automaton over the 16 row-pair letters, built lazily: ``fn(state, g)`` gives the
    next state (any hashable), ``start`` the initial one.  States are numbered as they are reached;
    0 is the start.  ``step(k, g)`` works on numbers."""

    def __init__(self, fn, start, label=""):
        self.fn, self.label = fn, label
        self.states = [start]
        self.index = {start: 0}
        self.cache = {}

    def step(self, k: int, g: int) -> int:
        key = (k, g)
        if key not in self.cache:
            n = self.fn(self.states[k], g)
            if n not in self.index:
                self.index[n] = len(self.states)
                self.states.append(n)
            self.cache[key] = self.index[n]
        return self.cache[key]

    @property
    def K(self) -> int:
        return len(self.states)

    def dead(self, k: int) -> bool:
        return self.states[k] == DEAD


def trivial_skeleton() -> Skeleton:
    return Skeleton(lambda s, g: s, (), "trivial")


def local_skeleton(m: int) -> Skeleton:
    """Remembers the last m row-pair letters."""
    if m == 0:
        return trivial_skeleton()
    return Skeleton(lambda s, g: (s + (g,))[-m:], (), f"local{m}")


def counter_skeleton(letters, p: int) -> Skeleton:
    """Counts the row-pair letters in ``letters`` modulo p."""
    T = frozenset(letters)
    return Skeleton(lambda s, g: (s + (g in T)) % p, 0, f"count{p}[{sorted(T)}]")


def marker_skeleton(classify) -> Skeleton:
    """Remembers ``classify(g)`` of the last letter for which it is not None."""
    return Skeleton(lambda s, g: s if classify(g) is None else classify(g), None, "marker")


def product_skeleton(*parts: Skeleton) -> Skeleton:
    """Run several automata side by side (states: tuples of their state numbers); dead as soon as
    one part is dead."""
    def fn(s, g):
        if s == DEAD:
            return DEAD
        n = tuple(p.step(k, g) for p, k in zip(parts, s))
        return DEAD if any(p.dead(k) for p, k in zip(parts, n)) else n
    return Skeleton(fn, tuple(0 for _ in parts), " x ".join(p.label for p in parts))


def minimize(skel: Skeleton, label: str | None = None) -> Skeleton:
    """The minimal deterministic automaton equivalent to ``skel`` for the purposes of the product
    graph: states are merged when they agree on death after every word (Moore refinement on the
    reachable part; the potential then lives on the classes).  Explores the whole reachable state
    space, so use it for automata of moderate size."""
    seen, order = {0}, [0]
    i = 0
    while i < len(order):
        k = order[i]
        i += 1
        for g in range(16):
            n = skel.step(k, g)
            if n not in seen:
                seen.add(n)
                order.append(n)
    cls = {k: (1 if skel.dead(k) else 0) for k in order}
    while True:
        sig = {k: (cls[k],) + tuple(cls[skel.step(k, g)] for g in range(16)) for k in order}
        ids = {}
        new = {k: ids.setdefault(sig[k], len(ids)) for k in order}
        if len(ids) == len(set(cls.values())):
            break
        cls = new
    dead_cls = {cls[k] for k in order if skel.dead(k)}
    table = {}
    for k in order:
        table[cls[k]] = tuple(cls[skel.step(k, g)] for g in range(16))
    rep = lambda c: DEAD if c in dead_cls else c                    # noqa: E731
    start = cls[0]

    def fn(s, g):
        if s == DEAD:
            return DEAD
        return rep(table[s][g])
    return Skeleton(fn, rep(start), label or f"min({skel.label})")


def extension_skeleton_np(W, depth: int = 1, direction: str = "up", widen: bool = False) -> Skeleton:
    """``extension_skeleton`` vectorized with numpy (same language, same minimal automaton): the
    state is (letters read, last two pair letters, set of possible (previous, current) added
    columns), the added columns encoded as integers (2 bits per added row: gen 0, gen 1).
    ``widen``: replace that set by the product of its two projections after every step.  The
    language only grows, so the pruning stays sound, and the automaton is smaller (for the full
    window set, where the exact automaton is too large for the product graph)."""
    tab = np.zeros(1 << 18, dtype=bool)
    for code in map(int, W):
        l, m, r = window_letters(code)
        tab[(l << 12) | (m << 6) | r] = True
    flip = lambda g: ((g & 1) << 1) | ((g >> 1) & 1) | ((g & 4) << 1) | ((g >> 1) & 4)  # noqa: E731
    na = 4 ** depth
    X = np.arange(na, dtype=np.int64)

    def rowval(a, g, row):          # 2-bit value (gen0 | gen1 << 1) of a row of the column
        if row < depth:
            return (a >> (2 * row)) & 3
        if row == depth:            # upper row of the pair
            return (g & 1) | (((g >> 2) & 1) << 1)
        return ((g >> 1) & 1) | (((g >> 3) & 1) << 1)

    def l3(a, g, r):                # 3-row column letter (rows r-1, r, r+1)
        d = 0
        for i, row in enumerate((r - 1, r, r + 1)):
            v = rowval(a, g, row)
            d = d | ((v & 1) << i) | (((v >> 1) & 1) << (i + 3))
        return d

    def fn(s, g):
        if s == DEAD:
            return DEAD
        if direction == "down":
            g = flip(g)
        n, gp, gc, codes = s
        if n == 0:
            out = X.copy()                                   # (cur = none, new)
        elif n == 1:
            out = (np.frombuffer(codes, dtype=np.int64)[:, None] * na + X[None, :]).ravel()
        else:
            arr = np.frombuffer(codes, dtype=np.int64)
            P, C = arr // na, arr % na
            ok = np.ones((len(arr), na), dtype=bool)
            for r in range(1, depth + 1):
                lp = l3(P, gp, r)[:, None]
                lc = l3(C, gc, r)[:, None]
                lx = l3(X, g, r)[None, :]
                ok &= tab[(lp << 12) | (lc << 6) | lx]
            i, j = np.nonzero(ok)
            out = C[i] * na + X[j]
        out = np.unique(out)
        if len(out) == 0:
            return DEAD
        if widen and n >= 1:
            a, b = np.unique(out // na), np.unique(out % na)
            out = (a[:, None] * na + b[None, :]).ravel()
        return (min(n + 1, 2), gc, g, out.astype(np.int64).tobytes())

    return minimize(Skeleton(fn, (0, -1, -1, b""), f"ext{depth}{direction}"), f"ext{depth}{direction}")


def extension_skeleton_py(W, depth: int = 1, direction: str = "up") -> Skeleton:
    """Accepts a row pair iff it extends by ``depth`` rows above ("up") or below ("down") with the
    rule holding on the interior columns of every row strictly inside the extended band, i.e. on
    the upper row of the pair and the added rows except the outermost (dead otherwise).  States:
    the set of possible last two columns of the added rows.  Restrictions of plane configurations
    always extend, so transitions whose top pair does not extend upward or whose bottom pair does
    not extend downward need no inequality: the certificate stays sound, and the fakes must now be
    bands of height 3 + 2 depth (both directions used).  Extendability is regular but not local,
    so even the trivial potential with this skeleton is not a window certificate."""
    triples = set()
    for code in map(int, W):
        triples.add(window_letters(code))

    def letter3(col, r):          # 3-row column letter (rows r-1, r, r+1) of a column tuple
        d = 0
        for i, rr in enumerate((r - 1, r, r + 1)):
            a, b = col[rr]
            d |= a << i | b << (i + 3)
        return d

    def pair_rows(g):             # row-pair letter -> ((row0 gen0, gen1), (row1 gen0, gen1))
        return ((g & 1, (g >> 2) & 1), ((g >> 1) & 1, (g >> 3) & 1))

    flip = lambda g: ((g & 1) << 1) | ((g >> 1) & 1) | ((g & 4) << 1) | ((g >> 1) & 4)  # noqa: E731
    import itertools
    auxes = list(itertools.product([(0, 0), (1, 0), (0, 1), (1, 1)], repeat=depth))

    def fn(s, g):
        if s == DEAD:
            return DEAD
        if direction == "down":   # mirror: the added rows go above the flipped pair
            g = flip(g)
        n, S = s
        r0, r1 = pair_rows(g)
        cols = [tuple(aux) + (r0, r1) for aux in auxes]     # rows 0..depth-1 added, then the pair
        out = set()
        for prev, cur in (S if n else [(None, None)]):
            for new in cols:
                if n >= 2 and not all((letter3(prev, r), letter3(cur, r), letter3(new, r)) in triples
                                      for r in range(1, depth + 1)):
                    continue
                out.add((cur, new))
        if not out:
            return DEAD
        return (min(n + 1, 2), frozenset(out))

    return minimize(Skeleton(fn, (0, frozenset()), f"ext{depth}{direction}"), f"ext{depth}{direction}")


# ----------------------------------------------------------------------------------------------
# the product graph

@dataclass
class Product:
    nverts: int                           # vertex 0 = start, 1 = terminal
    verts: list                           # descriptions
    edges: list                           # (s, t, kind, data): kind 'step' (k, k', c, chi or None) or 'term' (k, k')
    K: int


def build_product(W: np.ndarray, skel: Skeleton, trim: bool = True) -> Product:
    """Reachable and co-reachable part of the product graph for window set W and skeleton
    (``trim=False``: the whole reachable part, as the Lean form needs)."""
    by_pair = defaultdict(list)            # (left, mid) -> [(right, chi of mid)]
    left_pairs = defaultdict(set)          # left -> {mid}
    for code in map(int, W):
        l, m, r = window_letters(code)
        by_pair[(l, m)].append((r, chi_of_letter(m), code))
        left_pairs[l].add(m)
    st = skel.step
    verts = [("start",), ("terminal",)]
    index = {("start",): 0, ("terminal",): 1}

    def vid(v):
        if v not in index:
            index[v] = len(verts)
            verts.append(v)
            todo.append(v)
        return index[v]

    edges = []
    todo = []
    dead = skel.dead
    for d0 in left_pairs:                  # start -> ('1', d0, k, k')
        k, kk = st(0, top(d0)), st(0, bot(d0))
        if dead(k) or dead(kk):
            continue
        edges.append((0, vid(("1", d0, k, kk)), "step", (0, 0, d0, None, None)))
    while todo:
        v = todo.pop()
        s = index[v]
        if v[0] == "1":
            _, d0, k, kk = v
            for d1 in left_pairs[d0]:
                n = ("2u", d0, d1, st(k, top(d1)), st(kk, bot(d1)))
                if dead(n[3]) or dead(n[4]):
                    continue
                edges.append((s, vid(n), "step", (k, kk, d1, None, None)))
        else:
            _, a, b, k, kk = v
            for c, chi, code in by_pair.get((a, b), ()):
                n = ("2c", b, c, st(k, top(c)), st(kk, bot(c)))
                if dead(n[3]) or dead(n[4]):
                    continue
                edges.append((s, vid(n), "step", (k, kk, c, chi, code)))
            if v[0] == "2c":
                edges.append((s, 1, "term", (k, kk)))
    if not trim:
        return Product(len(verts), verts, edges, skel.K)
    # co-reachability to the terminal
    rev = defaultdict(list)
    for e, (s, t, _, _) in enumerate(edges):
        rev[t].append(s)
    alive = {1}
    stack = [1]
    while stack:
        t = stack.pop()
        for s in rev[t]:
            if s not in alive:
                alive.add(s)
                stack.append(s)
    edges = [e for e in edges if e[0] in alive and e[1] in alive]
    return Product(len(verts), verts, edges, skel.K)


# ----------------------------------------------------------------------------------------------
# the LP

@dataclass
class StripCert:
    eta: float
    C: float
    phi: np.ndarray                       # (K, 16)
    psi: np.ndarray                       # (K,)
    h: np.ndarray
    dual: np.ndarray                      # flow on product edges
    product: Product
    status: str


def symmetry_tables(names=("rot", "flip", "swap")) -> list[np.ndarray]:
    """Permutation tables of window codes for the coupling: 90-degree rotation, reflection
    (i -> -i), exchange of the generations."""
    out = []
    for n in names:
        if n == "rot":
            out.append(pairwin.rot90_table())
        elif n == "swap":
            out.append(pairwin.phase_swap_table())
        elif n == "flip":
            out.append(pairwin._permute(np.arange(pairwin.NCODES, dtype=np.int64), lambda q: (-q[0], q[1], q[2])))
    return out


def _pdhg(c, A, b, lo, hi, method, x0=None):
    """The LP by restarted PDHG (:mod:`gol_density.pdhg`, CPU or GPU): fixed variables are
    substituted, finite bounds become rows, wide symmetric bounds (|bound| >= 1e3, the LP's
    regularization) are dropped.  ``method`` = "pdhg" or "pdhg:TOL:MAXITER[:v]" (v: progress lines).  The result is
    approximate; claims go through ``verify_exact`` as always."""
    from types import SimpleNamespace
    from . import pdhg
    parts = method.split(":")
    tol = float(parts[1]) if len(parts) > 1 else 1e-7
    maxit = int(parts[2]) if len(parts) > 2 else 200000
    A = sp.csr_matrix(A)
    lo, hi = np.asarray(lo, float), np.asarray(hi, float)
    n = A.shape[1]
    fixed = lo == hi
    free = ~fixed
    shift = A[:, fixed] @ lo[fixed]
    Af = A[:, free]
    rows, rhs = [Af], [np.asarray(b, float) - shift]
    lof, hif = lo[free], hi[free]
    keep_lo = np.isfinite(lof) & (lof > -1e3 + 1e-9)
    keep_hi = np.isfinite(hif) & (hif < 1e3 - 1e-9)
    nf = Af.shape[1]
    if keep_lo.any():
        k = np.flatnonzero(keep_lo)
        rows.append(sp.csr_matrix((-np.ones(len(k)), (np.arange(len(k)), k)), shape=(len(k), nf)))
        rhs.append(-lof[k])
    if keep_hi.any():
        k = np.flatnonzero(keep_hi)
        rows.append(sp.csr_matrix((np.ones(len(k)), (np.arange(len(k)), k)), shape=(len(k), nf)))
        rhs.append(hif[k])
    M = sp.vstack(rows).tocsr()
    M.eliminate_zeros()
    cf = np.asarray(c, float)[free]
    used = np.diff(M.tocsc().indptr) > 0          # empty columns (cancelling coupling terms) break
    assert np.all(cf[~used] == 0)                 # the step-size rule; they do not matter
    op = pdhg.SparseOperator(M[:, used], np.concatenate(rhs), cf[used])
    verbose = len(parts) > 3 and parts[3] == "v"
    y0 = None
    if x0 is not None:
        y0 = np.asarray(x0, float)[free][used]
    # (2026-12-20) PDHG_CKPT=path: save the iterate (operator space) every PDHG_CKPT_EVERY seconds (default 3600)
    # and resume from it when the file exists, so that a solve longer than one job continues in the next one.
    # The operator must be the same: the LP is rebuilt deterministically from the same environment (the shapes
    # are checked).
    import os as _os
    ck_path = _os.environ.get("PDHG_CKPT")
    ck_kw = {}
    if ck_path and parts[0] == "hpdhg":
        if _os.path.exists(ck_path):
            z_ = np.load(ck_path)
            if z_["y"].shape[0] == op.nv and z_["mu"].shape[0] == sum(sh["b"] - sh["a"] for sh in op.shards):
                y0 = z_["y"]
                ck_kw.update(mu0=z_["mu"], it0=int(z_["iterations"]), omega0=float(z_["omega"]))
                print(f"PDHG_CKPT: resuming from {ck_path} at iteration {int(z_['iterations'])} "
                      f"(kkt {float(z_['kkt']):.2e})", flush=True)
            else:
                print(f"PDHG_CKPT: {ck_path} does not match this LP (shapes); starting afresh", flush=True)

        def _ckpt(y_, mu_, info):
            tmp = ck_path + ".tmp.npz"
            np.savez(tmp, y=y_, mu=mu_, iterations=info["iterations"], omega=info["omega"], kkt=info["kkt"],
                     primal=info["primal"], dual=info["dual"])
            _os.replace(tmp, ck_path)
        ck_kw.update(checkpoint=_ckpt, checkpoint_every=float(_os.environ.get("PDHG_CKPT_EVERY", "3600")))
    if parts[0] == "hpdhg":       # (2026-12-10) reflected restarted Halpern PDHG (cuPDLP+)
        res = pdhg.solve_operator_halpern(op, tol=tol, max_iter=maxit, y0=y0,
                                          log=(lambda m: print(m, flush=True)) if verbose else None, log_every=600.0,
                                          **ck_kw)
    else:
        res = pdhg.solve_operator(op, tol=tol, max_iter=maxit, eta_cap=10.0, y0=y0,
                                  log=(lambda m: print(m, flush=True)) if verbose else None, log_every=600.0)
    yfull = np.zeros(nf)
    yfull[used] = res.y
    x = lo.copy()
    x[free] = yfull
    m = A.shape[0]
    mu = np.asarray(res.mu)[:m]
    return SimpleNamespace(status=0, message=f"pdhg kkt {res.kkt:.2e} after {res.iterations} iterations",
                           x=x, ineqlin=SimpleNamespace(marginals=-mu))


def _linprog(c, A, b, lo, hi, method, x0=None, row_lo=None):
    """min c x s.t. A x <= b, lo <= x <= hi.  ``method`` is a scipy HiGHS method, or
    'highspy-ipm' (interior point without crossover) / 'highspy-pdlp' (first-order), which call
    HiGHS directly and skip the crossover that dominates large strip LPs.  Returns an object with
    status, message, x and ineqlin.marginals (scipy's sign convention)."""
    if method.startswith("pdhg") or method.startswith("hpdhg"):
        return _pdhg(c, A, b, lo, hi, method, x0=x0)
    if not method.startswith("highspy"):
        return linprog(c, A_ub=A, b_ub=b, bounds=list(zip(lo, hi)), method=method)
    import os
    import highspy
    from types import SimpleNamespace
    A = sp.csr_matrix(A)
    h = highspy.Highs()
    h.setOptionValue("output_flag", bool(os.environ.get("HIGHS_LOG")))
    # X.5 (2026-12-11): HIGHS_OPTS="ipm_optimality_tolerance=1e-6,..." loosens the IPM stop; the
    # centre-rounding pipeline only reads the tight set from the point, and the exact check decides
    if method == "highspy-ipmx":             # interior point, then crossover to a vertex
        h.setOptionValue("solver", "ipm")
        h.setOptionValue("run_crossover", "on")
    else:
        h.setOptionValue("solver", method.split("-", 1)[1])
        h.setOptionValue("run_crossover", "off")
    for kv in filter(None, os.environ.get("HIGHS_OPTS", "").split(",")):
        key, val = kv.split("=")
        for conv in (int, float, str):            # integer options reject floats silently
            try:
                v = conv(val)
            except ValueError:
                continue
            if h.setOptionValue(key, v) == highspy.HighsStatus.kOk:
                break
        else:
            print(f"HIGHS_OPTS: {key}={val} rejected", flush=True)
    lp = highspy.HighsLp()
    lp.num_col_, lp.num_row_ = A.shape[1], A.shape[0]
    lp.col_cost_ = np.asarray(c, float)
    lp.col_lower_ = np.asarray(lo, float)
    lp.col_upper_ = np.asarray(hi, float)
    # row_lo (2026-12-13): lower row bounds, e.g. equalities (row_lo = b) without paired inequalities
    lp.row_lower_ = (np.full(A.shape[0], -highspy.kHighsInf) if row_lo is None
                     else np.where(np.isfinite(row_lo), row_lo, -highspy.kHighsInf).astype(float))
    lp.row_upper_ = np.asarray(b, float)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32)
    lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data.astype(float)
    h.passModel(lp)
    h.run()
    st = h.getModelStatus()
    if st != highspy.HighsModelStatus.kOptimal and method == "highspy-ipm":
        # IPM stalled short of tolerance (typical for coupled LPs): PDLP is robust there (A3 with
        # up/down extension, 2e5 edges: 345 s, while crossover from the stalled point took > 45 min)
        h.clearSolver()
        h.setOptionValue("solver", "pdlp")
        h.run()
        st = h.getModelStatus()
    ok = st == highspy.HighsModelStatus.kOptimal
    sol = h.getSolution()
    return SimpleNamespace(status=0 if ok else 2, message=h.modelStatusToString(st),
                           x=np.array(sol.col_value), ineqlin=SimpleNamespace(marginals=np.array(sol.row_dual)))


def solve(W: np.ndarray, skel: Skeleton, eta: float | None = None, C_weight: float = 1e-4,
          product: Product | None = None, bound: float = 1e3, couple=(), method: str = "highs",
          lindley=None, phi_proj=None, warm=None) -> StripCert:
    """Minimize eta (+ C_weight * C) over regular potentials on the skeleton; if eta is given,
    fix it and minimize C.  Variables: phi (used (k, g) pairs), psi, h (vertices), eta, C, and for
    each coupling table T a function g_T on the window codes, entering the bulk inequality as
    g_T(w) - g_T(T w).  Coupling is sound because a maximizing invariant measure can be averaged over
    the symmetries, which makes these terms vanish in expectation, and the strip bound only needs
    expectations (ROADMAP, Programme I).

    ``lindley=(mu, nu)`` (0 <= mu, nu < 1) asks instead for a regular A with

        (1 - mu) A(u') >= A(u) + E   and   (1 - nu) A(u') >= E,     E = sum (chi - eta) - C,

    on every transition (two product LPs sharing phi, psi, eta, C).  Then P = max(0, A) satisfies
    P(u') >= P(u) + E: if A(u) >= 0 and A(u) + E > 0 the first gives A(u') >= A(u) + E; if A(u) < 0
    and E > 0 the second gives A(u') >= E; otherwise P(u') >= 0 is enough.  So the strip bound holds
    with P; mu = 0 and the second family dropped is the plain certificate.  This is the shape of the
    exact potentials of open strips (a queue of row excesses, P' = max(0, P + chi - 1);
    search/open_strip.py, 2026-12-04), which a plain regular potential cannot represent."""
    P = product or build_product(W, skel)
    K = skel.K
    var = {}
    pj = phi_proj or (lambda k: k)          # phi_proj: tie phi, psi across skeleton states (e.g. k -> 0)

    def v(key):
        if key not in var:
            var[key] = len(var)
        return var[key]

    v("eta"), v("C"), v(("h", 0)), v(("h", 1))
    Wset = set(map(int, W))
    rows, cols, vals, rhs = [], [], [], []
    fams = [("h", 1.0, 1.0)] if lindley is None else [("h", 1.0 - lindley[0], 1.0), ("h2", 1.0 - lindley[1], 0.0)]
    nr = len(P.edges)
    r = -1
    for hname, sb, st_ in fams:
      v((hname, 0)), v((hname, 1))
      for (s, t, kind, data) in P.edges:
        r += 1
        coef = defaultdict(float)
        coef[v((hname, t))] += 1.0
        coef[v((hname, s))] -= 1.0
        if kind == "step":
            k, kk, c, chi, code = data
            coef[v(("phi", pj(kk), bot(c)))] -= sb
            coef[v(("phi", pj(k), top(c)))] += st_
            if chi is not None:
                coef[v("eta")] -= 1.0
                for ti, T in enumerate(couple):
                    img = int(T[code])
                    assert img in Wset, "window set not closed under the coupling"
                    coef[v(("g", ti, code))] -= 1.0
                    coef[v(("g", ti, img))] += 1.0
                rhs.append(-float(chi))
            else:
                rhs.append(0.0)
        else:
            k, kk = data
            coef[v(("psi", pj(kk)))] -= sb
            coef[v(("psi", pj(k)))] += st_
            rhs.append(0.0)
        for j, x in coef.items():
            if x != 0.0:
                rows.append(r)
                cols.append(j)
                vals.append(x)
    for hname, _, _ in fams:
        r += 1
        rows += [r, r]
        cols += [v((hname, 1)), v("C")]
        vals += [-1.0, -1.0]
        rhs.append(0.0)
    nvar = len(var)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(r + 1, nvar))
    cvec = np.zeros(nvar)
    lo = np.full(nvar, -bound)
    hi = np.full(nvar, bound)
    for hname, _, _ in fams:
        lo[var[(hname, 0)]] = hi[var[(hname, 0)]] = 0.0
    lo[var["C"]], hi[var["C"]] = 0.0, np.inf
    if eta is None:
        cvec[var["eta"]] = 1.0
        cvec[var["C"]] = C_weight
        lo[var["eta"]], hi[var["eta"]] = 0.0, 1.0
    else:
        cvec[var["C"]] = 1.0
        lo[var["eta"]] = hi[var["eta"]] = eta
    x0 = None
    if warm is not None:                    # warm(key) -> value for a variable key (lifted solution)
        x0 = np.zeros(nvar)
        for key, j in var.items():
            val = warm(key)
            if val is not None:
                x0[j] = val
        x0 = np.clip(x0, lo, hi)
    res = _linprog(cvec, A, np.array(rhs), lo, hi, method, x0=x0)
    if res.status != 0:
        return StripCert(np.nan, np.nan, None, None, None, None, P, res.message)
    x = res.x
    phi = np.zeros((K, 16))
    psi = np.zeros(K)
    h = np.zeros(P.nverts)
    g = {}
    for key, j in var.items():
        if isinstance(key, tuple):
            if key[0] == "phi":
                phi[key[1], key[2]] = x[j]
            elif key[0] == "psi":
                psi[key[1]] = x[j]
            elif key[0] == "h":
                h[key[1]] = x[j]
            elif key[0] == "g":
                g[key[1:]] = x[j]
    if phi_proj is not None:                # spread tied values back to every state
        phi = np.array([phi[pj(k)] for k in range(K)])
        psi = np.array([psi[pj(k)] for k in range(K)])
    dual = -res.ineqlin.marginals[:nr]
    cert = StripCert(float(x[var["eta"]]), float(x[var["C"]]), phi, psi, h, dual, P, "optimal")
    cert.g = g
    return cert


def verify(W: np.ndarray, skel: Skeleton, cert: StripCert, wmax: int = 4) -> float:
    """Brute-force check on small widths: the largest violation of
    P(u') - P(u) - sum (chi - eta) + C >= 0 over all valid transitions of widths 1..wmax
    (side columns any letter consistent with some window).  Returns the worst slack (>= -1e-7 ok)."""
    by_pair = defaultdict(list)
    left_pairs = defaultdict(set)
    for code in map(int, W):
        l, m, r = window_letters(code)
        by_pair[(l, m)].append((r, chi_of_letter(m)))
        left_pairs[l].add(m)
    worst = np.inf
    assert not getattr(cert, "g", None), "verify() checks uncoupled certificates only"
    phi, psi, st = cert.phi, cert.psi, skel.step

    def rec(word_last2, k, kk, acc, depth, checked):
        nonlocal worst
        if checked and depth >= 3:
            worst = min(worst, acc + psi[kk] - psi[k] + cert.C)
        if depth >= wmax + 2:
            return
        a, b = word_last2
        for c, chi in by_pair.get((a, b), ()):
            rec((b, c), st(k, top(c)), st(kk, bot(c)),
                acc + phi[kk, bot(c)] - phi[k, top(c)] - (chi - cert.eta), depth + 1, True)

    for d0 in left_pairs:
        k0, kk0 = st(0, top(d0)), st(0, bot(d0))
        a0 = phi[0, bot(d0)] - phi[0, top(d0)]
        for d1 in left_pairs[d0]:
            rec((d0, d1), st(k0, top(d1)), st(kk0, bot(d1)),
                a0 + phi[kk0, bot(d1)] - phi[k0, top(d1)], 2, False)
    return worst


# ----------------------------------------------------------------------------------------------
# skeleton fakes and refinement (OS prop:cegar)

def fake_cycles(cert: StripCert, maxcycles: int = 200, tol: float = 1e-9):
    """Decompose the dual circulation on checked edges into cycles (horizontally periodic 3-row
    bands).  Returns [(weight, [column letters], mean chi)] in order of extraction."""
    P = cert.product
    rem = {}
    out_edges = defaultdict(list)
    for i, (s, t, kind, data) in enumerate(P.edges):
        if kind == "step" and data[3] is not None and cert.dual[i] > tol and t > 1:
            rem[i] = cert.dual[i]
            out_edges[s].append(i)
    cycles = []
    while rem and len(cycles) < maxcycles:
        i0 = max(rem, key=rem.get)
        path, seen = [i0], {P.edges[i0][0]: 0}
        cur = P.edges[i0][1]
        ok = True
        while cur not in seen:
            seen[cur] = len(path)
            cand = [i for i in out_edges[cur] if rem.get(i, 0) > tol]
            if not cand:
                ok = False
                break
            j = max(cand, key=rem.get)
            path.append(j)
            cur = P.edges[j][1]
        if not ok:
            del rem[i0]
            continue
        cyc = path[seen[cur]:]
        w = min(rem[i] for i in cyc)
        for i in cyc:
            rem[i] -= w
            if rem[i] <= tol:
                del rem[i]
        letters = [P.edges[i][3][2] for i in cyc]
        chis = [P.edges[i][3][3] for i in cyc]
        cycles.append((w, letters, float(np.mean(chis))))
    return cycles


def band_picture(letters) -> list[str]:
    """The three rows of a band (S stator, . dead, a/b rotor live in generation 0/1)."""
    ch = lambda a, b: "S" if a and b else "." if not a and not b else "a" if a else "b"
    return ["".join(ch((d >> (r + 1)) & 1, (d >> (r + 4)) & 1) for d in letters) for r in (-1, 0, 1)]


def factor_skeleton(sequences, L: int) -> Skeleton:
    """Remembers the longest suffix (length <= L) of the row read so far that is a factor of one of
    the given cyclic sequences of row-pair letters (a factor automaton; state () = no match)."""
    facts = set()
    for seq in sequences:
        p = len(seq)
        ext = list(seq) * (L // p + 2)
        for i in range(p):
            for l in range(1, L + 1):
                facts.add(tuple(ext[i:i + l]))

    def fn(s, g):
        s = (s + (g,))[-L:]
        while s and s not in facts:
            s = s[1:]
        return s

    sk = Skeleton(fn, (), f"factor{L}[{len(sequences)}]")
    sk.facts = facts
    return sk


def word_skeleton(words) -> Skeleton:
    """Aho-Corasick automaton of a set of words over the row-pair letters (2026-12-11, structure note
    thm:necklace c): the state is the longest suffix of the input that is a prefix of one of the words.
    It never rejects, so a product with it is a memory-only refinement (certificates pull back and eta
    can only fall); it is definite (the state depends on the last max|w| letters only)."""
    words = [tuple(w) for w in words]
    prefixes = {w[:i] for w in words for i in range(len(w) + 1)}

    def fn(s, g):
        s = s + (g,)
        while s not in prefixes:
            s = s[1:]
        return s

    return Skeleton(fn, (), "words[" + ",".join("".join("%x" % g for g in w) for w in words) + "]")


def with_words_env(sk: Skeleton) -> Skeleton:
    """``sk`` times the word automaton of the environment variable WORDS (comma-separated hex words),
    as in search/strip_group_cert.py; ``sk`` itself when WORDS is unset.  The Lean exporters call this,
    so their numbering matches the certificate's."""
    import os
    if not os.environ.get("WORDS"):
        return sk
    words = [tuple(int(ch, 16) for ch in w) for w in os.environ["WORDS"].split(",")]
    return product_skeleton(sk, word_skeleton(words))


def run_stats(skel: Skeleton, seq) -> dict:
    """(state, letter) frequencies of the eventually periodic run of ``skel`` over the cyclic
    sequence ``seq`` (per column, averaged over the run's period)."""
    p = len(seq)
    k = 0
    seen = {}
    starts = []
    while k not in seen:                   # state at period boundaries
        seen[k] = len(starts)
        starts.append(k)
        for g in seq:
            k = skel.step(k, g)
    cyc = starts[seen[k]:]
    out = defaultdict(float)
    for k0 in cyc:
        k = k0
        for g in seq:
            out[(k, g)] += 1.0 / len(cyc)
            k = skel.step(k, g)
    return out


def discrepancy(skel: Skeleton, bands) -> float:
    """How strongly an automaton separates the top from the bottom row pairs of a skeleton fake:
    sum over (state, letter) of |top frequency - bottom frequency|, bands weighted by the dual."""
    tot = defaultdict(float)
    for w, letters, _ in bands:
        for (key, f) in run_stats(skel, [top(d) for d in letters]).items():
            tot[key] += w * f
        for (key, f) in run_stats(skel, [bot(d) for d in letters]).items():
            tot[key] -= w * f
    return float(sum(abs(v) for v in tot.values()))


def solve_bulk(W: np.ndarray, skel: Skeleton, beta: float | None, product: Product | None = None,
               method: str = "highs-ipm"):
    """Bulk certificate with bounded potentials, for the size of HB violators (OS prop:size).

    Only the checked edges between interior vertices are used: for every interior column of a
    strip (at least two columns from its sides)
        chi - eta <= phi(k', bot) - phi(k, top) + h(s) - h(t),
    with phi and h in [0, beta].  Summing over a finite Q inside a strip that contains it with that
    margin, the potentials telescope along columns (phi) and rows (h), so
        2 chi(Q) = q(Q) <= 2 eta |Q| + beta |dQ|,
    for every configuration (no coupling here: coupled certificates bound measures only).  With
    q(Q) > |dQ| for an HB violator and |dQ| >= 4 sqrt|Q|: |Q| > 4 (1 - beta)^2 / eta^2.
    Returns (eta, used beta)."""
    P = product or build_product(W, skel)
    var = {}

    def v(key):
        if key not in var:
            var[key] = len(var)
        return var[key]

    v("eta")
    rows, cols, vals, rhs = [], [], [], []
    r = 0
    for (s, t, kind, data) in P.edges:
        if kind != "step" or data[3] is None or P.verts[s][0] != "2c" or t < 2 or P.verts[t][0] != "2c":
            continue
        k, kk, c, chi, code = data
        coef = defaultdict(float)
        coef[v(("h", t))] += 1.0
        coef[v(("h", s))] -= 1.0
        coef[v(("phi", kk, bot(c)))] -= 1.0
        coef[v(("phi", k, top(c)))] += 1.0
        coef[v("eta")] -= 1.0
        for j, x in coef.items():
            if x != 0.0:
                rows.append(r)
                cols.append(j)
                vals.append(x)
        rhs.append(-float(chi))
        r += 1
    nvar = len(var)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(r, nvar))
    cvec = np.zeros(nvar)
    cvec[var["eta"]] = 1.0
    hi = beta if beta is not None else 1e3
    bounds = [(0.0, hi)] * nvar
    bounds[var["eta"]] = (0.0, 1.0)
    res = linprog(cvec, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method=method)
    if res.status != 0:
        return np.nan, beta
    x = res.x
    osc = max(x[j] for key, j in var.items() if key != "eta") - min(x[j] for key, j in var.items() if key != "eta")
    return float(x[var["eta"]]), float(osc)


def upper_cell(g: int) -> int:
    """State (2 bits) of the upper cell of a row-pair letter."""
    return (g & 1) | (((g >> 2) & 1) << 1)


def lower_cell(g: int) -> int:
    """State (2 bits) of the lower cell of a row-pair letter."""
    return ((g >> 1) & 1) | (((g >> 3) & 1) << 1)


def projected_local_skeleton(m: int, proj=upper_cell, name="upper") -> Skeleton:
    """Remembers the projections of the last m row-pair letters (e.g. one row of the pair)."""
    return Skeleton(lambda s, g: (s + (proj(g),))[-m:], (), f"{name}{m}")


def verify_exact(cert: StripCert, couple=(), denom: int = 1 << 24):
    """Exact bound from a floating certificate.  phi, g and h are rounded to multiples of 1/denom;
    then eta_v = max over checked edges between interior vertices of
        chi - phi(k', bot) + phi(k, top) - g(w) + g(Tw) + h(t) - h(s)
    is computed in integers.  Every cycle of the product graph lies on such edges, so its mean excess
    is at most eta_v: density <= 1/2 + eta_v / 2 (with couple: for the coupled argument).  Returns
    eta_v as a Fraction."""
    from fractions import Fraction
    P = cert.product
    rnd = lambda x: int(round(float(x) * denom))          # noqa: E731
    phi = {(k, g): rnd(cert.phi[k, g]) for k in range(cert.phi.shape[0]) for g in range(16)}
    h = [rnd(x) for x in cert.h]
    gg = {key: rnd(v) for key, v in getattr(cert, "g", {}).items()}
    best = None
    for (s, t, kind, data) in P.edges:
        if kind != "step" or data[3] is None or t < 2 or P.verts[s][0] != "2c":
            continue
        k, kk, c, chi, code = data
        val = chi * denom - phi[(kk, bot(c))] + phi[(k, top(c))] + h[t] - h[s]
        for ti, T in enumerate(couple):
            val += -gg.get((ti, code), 0) + gg.get((ti, int(T[code])), 0)
        best = val if best is None or val > best else best
    return Fraction(best, denom)


# ----------------------------------------------------------------------------------------------
# max-plus skeletons with an intertwiner (compute roadmap M.2, def:maxplus, prop:intertwiner)

def solve_modes(W, skel: Skeleton, nmodes: int = 2, couple=(), method: str = "highspy-ipm",
                bound: float = 1e3, C_weight: float = 1e-4, tau: str = "copy"):
    """A max-plus skeleton N = skel x {modes}: a run may switch to any mode at every column, with
    weights phi(k, m, g, m') on the transitions (k, m) -g-> (step(k, g), m') and psi(k, m) at the end;
    P_N(u) = the maximum over mode sequences.  Intertwiner: the bottom run takes the top run's mode
    sequence (a valid run, N being complete).  The LP asks, for every valid transition and every top
    mode sequence, wt(bottom run) >= wt(top run) + sum (chi - eta) - C; then
    P_N(u') >= P_N(u) + sum (chi - eta) - C, and the strip bound holds with P_N [CR prop:intertwiner].
    With nmodes = 1 this is ``solve``.  ``tau="delay"``: the bottom run takes the top run's previous
    mode instead (credit shifted by one column); vertices then carry both modes."""
    delay = tau == "delay"
    by_pair = defaultdict(list)
    left_pairs = defaultdict(set)
    for code in map(int, W):
        l, m, r = window_letters(code)
        by_pair[(l, m)].append((r, chi_of_letter(m), code))
        left_pairs[l].add(m)
    st, dead = skel.step, skel.dead
    M = range(nmodes)
    verts = [("start",), ("terminal",)]
    index = {("start",): 0, ("terminal",): 1}
    todo, edges = [], []

    def vid(v):
        if v not in index:
            index[v] = len(verts)
            verts.append(v)
            todo.append(v)
        return index[v]
    for d0 in left_pairs:
        k, kk = st(0, top(d0)), st(0, bot(d0))
        if dead(k) or dead(kk):
            continue
        for m2 in M:                          # first transition: from the start state, mode 0 -> m2
            mb2 = 0 if delay else m2
            edges.append((0, vid(("1", d0, k, kk, m2, mb2)), (0, 0, 0, 0, d0, m2, mb2, None, None)))
    while todo:
        v = todo.pop()
        s = index[v]
        if v[0] == "1":
            _, d0, k, kk, m, mb = v
            for d1 in left_pairs[d0]:
                k2, kk2 = st(k, top(d1)), st(kk, bot(d1))
                if dead(k2) or dead(kk2):
                    continue
                for m2 in M:
                    mb2 = m if delay else m2
                    edges.append((s, vid(("2u", d0, d1, k2, kk2, m2, mb2)), (k, kk, m, mb, d1, m2, mb2, None, None)))
        else:
            _, a, b, k, kk, m, mb = v
            for c, chi, code in by_pair.get((a, b), ()):
                k2, kk2 = st(k, top(c)), st(kk, bot(c))
                if dead(k2) or dead(kk2):
                    continue
                for m2 in M:
                    mb2 = m if delay else m2
                    edges.append((s, vid(("2c", b, c, k2, kk2, m2, mb2)), (k, kk, m, mb, c, m2, mb2, chi, code)))
            if v[0] == "2c":
                edges.append((s, 1, ("term", k, kk, m, mb)))
    # co-reachability
    rev = defaultdict(list)
    for (s, t, _) in edges:
        rev[t].append(s)
    alive, stack = {1}, [1]
    while stack:
        t = stack.pop()
        for s in rev[t]:
            if s not in alive:
                alive.add(s)
                stack.append(s)
    edges = [e for e in edges if e[0] in alive and e[1] in alive]
    var = {}
    v_ = lambda key: var.setdefault(key, len(var))    # noqa: E731
    v_("eta"), v_("C"), v_(("h", 0)), v_(("h", 1))
    rows, cols, vals, rhs = [], [], [], []
    for r, (s, t, data) in enumerate(edges):
        coef = defaultdict(float)
        coef[v_(("h", t))] += 1.0
        coef[v_(("h", s))] -= 1.0
        if data[0] == "term":
            _, k, kk, m, mb = data
            coef[v_(("psi", kk, mb))] -= 1.0
            coef[v_(("psi", k, m))] += 1.0
            rhs.append(0.0)
        else:
            k, kk, m, mb, c, m2, mb2, chi, code = data
            coef[v_(("phi", kk, mb, bot(c), mb2))] -= 1.0
            coef[v_(("phi", k, m, top(c), m2))] += 1.0
            if chi is not None:
                coef[v_("eta")] -= 1.0
                for ti, T in enumerate(couple):
                    coef[v_(("g", ti, code))] -= 1.0
                    coef[v_(("g", ti, int(T[code])))] += 1.0
                rhs.append(-float(chi))
            else:
                rhs.append(0.0)
        for j, x in coef.items():
            if x:
                rows.append(r); cols.append(j); vals.append(x)
    nr = len(edges)
    rows += [nr, nr]; cols += [v_(("h", 1)), v_("C")]; vals += [-1.0, -1.0]; rhs.append(0.0)
    nvar = len(var)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nr + 1, nvar))
    cvec = np.zeros(nvar); cvec[var["eta"]] = 1.0; cvec[var["C"]] = C_weight
    lo, hi = np.full(nvar, -bound), np.full(nvar, bound)
    lo[var[("h", 0)]] = hi[var[("h", 0)]] = 0.0
    lo[var["C"]], hi[var["C"]] = 0.0, np.inf
    lo[var["eta"]], hi[var["eta"]] = 0.0, 1.0
    res = _linprog(cvec, A, np.array(rhs), lo, hi, method)
    if res.status != 0:
        return None, len(edges), res.message
    x = res.x
    # exact check: the maximum cycle mean of the '2c' part with rounded weights
    D = 1 << 24
    rnd = lambda key: int(round(float(x[var[key]]) * D)) if key in var else 0    # noqa: E731
    gv = {key: rnd(key) for key in var if isinstance(key, tuple) and key[0] == "g"}
    s_, t_, w_ = [], [], []
    for (s, t, data) in edges:
        if data[0] == "term" or data[7] is None:
            continue
        k, kk, m, mb, c, m2, mb2, chi, code = data
        w = chi * D - rnd(("phi", kk, mb, bot(c), mb2)) + rnd(("phi", k, m, top(c), m2))
        for ti, T in enumerate(couple):
            w += -gv.get(("g", ti, code), 0) + gv.get(("g", ti, int(T[code])), 0)
        s_.append(s); t_.append(t); w_.append(w)
    exact = _exact_cycle_mean(len(verts), s_, t_, w_, D)
    return float(x[var["eta"]]), len(edges), exact


def _exact_cycle_mean(n, s_, t_, w_, denom):
    import os
    import subprocess
    import tempfile
    from fractions import Fraction
    with tempfile.TemporaryDirectory() as td:
        fin = os.path.join(td, "g.bin")
        with open(fin, "wb") as fh:
            np.array([n, len(s_)], dtype=np.int64).tofile(fh)
            np.asarray(s_, dtype=np.int32).tofile(fh)
            np.asarray(t_, dtype=np.int32).tofile(fh)
            np.asarray(w_, dtype=np.int64).tofile(fh)
        out = subprocess.run([_cycle_mean_binary(), fin], capture_output=True, text=True).stdout.split()
    if not out or out[0] == "acyclic":
        return None
    return (Fraction(int(out[0]), int(out[1]) * denom), out[2] == "certified")


# ----------------------------------------------------------------------------------------------
# compact product graphs in flat arrays (compute roadmap G.4)

def skeleton_table(skel: Skeleton) -> np.ndarray:
    """The reachable part of a skeleton as an int32 table (K, 16) of next-state indices, -1 for the
    reject state; row 0 is the start.  Indices are those of ``skel`` (states are explored in order)."""
    seen, order = {0}, [0]
    i = 0
    while i < len(order):
        k = order[i]
        i += 1
        for g in range(16):
            n = skel.step(k, g)
            if not skel.dead(n) and n not in seen:
                seen.add(n)
                order.append(n)
    K = skel.K
    tab = np.full((K, 16), -1, dtype=np.int32)
    for k in order:
        for g in range(16):
            n = skel.step(k, g)
            tab[k, g] = -1 if skel.dead(n) else n
    return tab


@dataclass
class ProductArrays:
    """The product graph of ``build_product`` in flat arrays (csrc/product_build.c)."""
    nverts: int
    src: np.ndarray
    dst: np.ndarray
    kind: np.ndarray            # 0 step, 1 term
    k: np.ndarray
    kk: np.ndarray
    c: np.ndarray               # column letter read (step edges)
    chi: np.ndarray             # excess of the middle letter, 127 = none
    vtype: np.ndarray           # 0 start, 1 terminal, 2 '1', 3 '2u', 4 '2c'
    va: np.ndarray
    vb: np.ndarray
    vk: np.ndarray
    vkk: np.ndarray
    K: int

    @property
    def nedges(self):
        return len(self.src)


def _product_binary():
    import os
    import subprocess
    root = os.path.join(os.path.dirname(__file__), "..", "..")
    src = os.path.join(root, "csrc", "product_build.c")
    exe = os.path.join(root, "bin", "product_build")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        os.makedirs(os.path.dirname(exe), exist_ok=True)
        subprocess.run(["cc", "-O3", "-o", exe, src], check=True)
    return exe


def build_product_arrays(W, skel: Skeleton, emit=None) -> ProductArrays:
    """``build_product`` in C, returning flat arrays (memory ~ 20 bytes per edge instead of a Python
    tuple per edge).  ``emit`` (2026-12-24): window codes; every vertex reachable through W is explored, but
    only the edges that read a window of ``emit`` are returned (the sea values of [SG])."""
    import os
    import subprocess
    import tempfile
    tab = skeleton_table(skel)
    def mask(codes):
        wl = np.zeros(1 << 18, dtype=np.uint8)
        for code in map(int, codes):
            l, m, r = window_letters(code)
            wl[(l << 12) | (m << 6) | r] = 1
        return wl
    with tempfile.TemporaryDirectory() as td:
        fw, ft, fo, fe = (os.path.join(td, x) for x in ("wl.bin", "tab.bin", "prod.bin", "emit.bin"))
        mask(W).tofile(fw)
        if emit is not None:
            mask(emit).tofile(fe)
        with open(ft, "wb") as fh:
            np.array([tab.shape[0]], dtype=np.int32).tofile(fh)
            tab.astype(np.int32).tofile(fh)
        subprocess.run([_product_binary(), fw, ft, fo] + ([fe] if emit is not None else []), check=True, capture_output=True)
        with open(fo, "rb") as fh:
            n, m = (int(x) for x in np.fromfile(fh, dtype=np.int64, count=2))
            rd = lambda dt, cnt: np.fromfile(fh, dtype=dt, count=cnt)   # noqa: E731
            src, dst = rd(np.int32, m), rd(np.int32, m)
            kind, k, kk = rd(np.int8, m), rd(np.int32, m), rd(np.int32, m)
            c, chi = rd(np.uint8, m), rd(np.int8, m)
            vtype, va, vb, vk, vkk = rd(np.int8, n), rd(np.uint8, n), rd(np.uint8, n), rd(np.int32, n), rd(np.int32, n)
    return ProductArrays(n, src, dst, kind, k, kk, c, chi, vtype, va, vb, vk, vkk, skel.K)


_TOP = np.array([0] * 64)
_BOT = np.array([0] * 64)


def _topbot():
    global _TOP, _BOT
    if not _TOP.any():
        _TOP = np.array([top(d) for d in range(64)])
        _BOT = np.array([bot(d) for d in range(64)])
    return _TOP, _BOT


def _finish_arrays(PA, method, m, n, K, o_h, o_phi, o_psi, nvar, gtop, gbot, step, term, hasx,
                   col_phi, col_psi, rhs, cvec, eta, keys_phi, keys_psi):
    """solve_arrays by matrix-free PDHG (pdhg.StripOperator); ``method`` = "mfpdhg[:TOL:MAXITER[:v]]".
    eta is constrained to [0, 1] and C >= 0 by extra rows folded into the cost: here eta and C are
    left free (the LP's optimum has eta in [0, 1] and C >= 0 in practice; the exact check does not
    depend on them)."""
    from . import pdhg
    parts = method.split(":")
    tol = float(parts[1]) if len(parts) > 1 else 1e-6
    maxit = int(parts[2]) if len(parts) > 2 else 400000
    verbose = len(parts) > 3 and parts[3] == "v"
    cpos = np.where(step, col_phi(PA.k, gtop), col_psi(PA.k))
    cneg = np.where(step, col_phi(PA.kk, gbot), col_psi(PA.kk))
    # h(start) = 0 is enforced inside the operator (the start vertex's entries are masked)
    op = pdhg.StripOperator(PA.src, PA.dst, cpos, cneg, hasx, rhs, cvec, nvar, o_h)
    res = pdhg.solve_operator(op, tol=tol, max_iter=maxit, eta_cap=10.0,
                              log=(lambda msg: print(msg, flush=True)) if verbose else None, log_every=600.0)
    x = np.asarray(res.y).copy()
    x[o_h] = 0.0
    phi = np.zeros((K, 16))
    phi[keys_phi // 16, keys_phi % 16] = x[o_phi:o_psi]
    psi = np.zeros(K)
    psi[keys_psi] = x[o_psi:]
    return StripCert(float(x[0]), float(x[1]), phi, psi, x[o_h:o_h + n], np.asarray(res.mu)[:m], PA,
                     f"mfpdhg kkt {res.kkt:.2e}")


def edge_window_classes(PA: ProductArrays, W) -> np.ndarray:
    """The class representative (``pairwin.canon_table``) of the window read by each product edge, -1
    on edges that read no window (chi = 127).  A window edge leaves a vertex holding the last two
    column letters (va, vb) and reads c: its window is (va, vb, c) (csrc/product_build.c).  For the
    defect-cost LP [SR def:kappa] (2026-12-12)."""
    lut = np.full(1 << 18, -1, dtype=np.int64)
    for code in map(int, W):
        l, m_, r = window_letters(code)
        lut[(l << 12) | (m_ << 6) | r] = code
    out = np.full(PA.nedges, -1, dtype=np.int64)
    hx = np.flatnonzero((PA.kind == 0) & (PA.chi != 127))
    s = PA.src[hx]
    code = lut[(PA.va[s].astype(np.int64) << 12) | (PA.vb[s].astype(np.int64) << 6) | PA.c[hx].astype(np.int64)]
    if (code < 0).any():
        raise ValueError("a window edge reads a window outside W")
    out[hx] = pairwin.canon_table()[code]
    return out


def solve_arrays(PA: ProductArrays, eta=None, C_weight: float = 1e-4, bound: float = 1e3,
                 method: str = "pdhg", eta_lo: float = 0.0, bonus=None, bonus_t=None) -> StripCert:
    """The uncoupled strip LP of ``solve``, assembled with numpy from a ``ProductArrays`` (no Python
    loop over edges), for products beyond 10^7 edges.  Same variables and rows as ``solve``.
    ``eta_lo < 0`` lets eta go negative: the gap of a window set without density-1/2 configurations
    (F.2, 2026-12-12: the defect-only worlds).  ``bonus`` (a boolean mask over the product edges; eta
    must be given): the defect-cost LP [SR def:kappa], maximize t in [0, 1] such that the excess
    chi + t on the masked edges still has slack eta; t is returned as ``cert.t``.  ``bonus_t``: fix t
    (a feasibility LP; the free-t LP has a dense column that slows interior point methods)."""
    TOP, BOT = _topbot()
    m, n, K = PA.nedges, PA.nverts, PA.K
    step = PA.kind == 0
    term = ~step
    gtop = TOP[PA.c]
    gbot = BOT[PA.c]
    # columns: 0 eta, 1 C, 2.. h (n), then phi (used (k, g)), then psi (used k)
    keys_phi = np.unique(np.concatenate([(PA.k[step].astype(np.int64) * 16 + gtop[step]),
                                         (PA.kk[step].astype(np.int64) * 16 + gbot[step])]))
    keys_psi = np.unique(np.concatenate([PA.k[term], PA.kk[term]]).astype(np.int64))
    o_h, o_phi = 2, 2 + n
    o_psi = o_phi + len(keys_phi)
    nvar = o_psi + len(keys_psi)
    col_phi = lambda kk_, g: o_phi + np.searchsorted(keys_phi, kk_.astype(np.int64) * 16 + g)  # noqa: E731
    col_psi = lambda kk_: o_psi + np.searchsorted(keys_psi, kk_.astype(np.int64))              # noqa: E731
    hasx = step & (PA.chi != 127)
    rhs = np.concatenate([np.where(hasx, -PA.chi.astype(np.float64), 0.0), [0.0]])
    cvec = np.zeros(nvar)
    if eta is None:
        cvec[0], cvec[1] = 1.0, C_weight
    else:
        cvec[1] = 1.0
    if method.startswith("mfpdhg"):
        A = lo = hi = None
        return _finish_arrays(PA, method, m, n, K, o_h, o_phi, o_psi, nvar, gtop, gbot, step, term, hasx,
                              col_phi, col_psi, rhs, cvec, eta, keys_phi, keys_psi)
    e = np.arange(m)
    rows, cols, vals = [e, e], [o_h + PA.dst, o_h + PA.src], [np.ones(m), -np.ones(m)]
    es = e[step]
    rows += [es, es]
    cols += [col_phi(PA.kk[step], gbot[step]), col_phi(PA.k[step], gtop[step])]
    vals += [-np.ones(len(es)), np.ones(len(es))]
    rows.append(e[hasx]); cols.append(np.zeros(int(hasx.sum()), dtype=np.int64)); vals.append(-np.ones(int(hasx.sum())))
    et = e[term]
    rows += [et, et]
    cols += [col_psi(PA.kk[term]), col_psi(PA.k[term])]
    vals += [-np.ones(len(et)), np.ones(len(et))]
    rows.append(np.array([m, m])); cols.append(np.array([o_h + 1, 1])); vals.append(np.array([-1.0, -1.0]))
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(m + 1, nvar))
    lo, hi = np.full(nvar, -bound), np.full(nvar, bound)
    lo[o_h] = hi[o_h] = 0.0
    lo[1], hi[1] = 0.0, np.inf
    if eta is None:
        lo[0], hi[0] = eta_lo, 1.0
    else:
        lo[0] = hi[0] = eta
    if bonus is not None:
        assert eta is not None, "the bonus LP needs a fixed eta"
        bm = np.flatnonzero(np.asarray(bonus, dtype=bool) & hasx)
        A = sp.hstack([A, sp.csr_matrix((np.ones(len(bm)), (bm, np.zeros(len(bm), dtype=np.int64))),
                                        shape=(m + 1, 1))]).tocsr()
        if bonus_t is None:
            cvec = np.concatenate([cvec * C_weight, [-1.0]])
            lo, hi = np.concatenate([lo, [0.0]]), np.concatenate([hi, [1.0]])
        else:
            cvec = np.concatenate([cvec, [0.0]])
            lo, hi = np.concatenate([lo, [bonus_t]]), np.concatenate([hi, [bonus_t]])
    if True:
        res = _linprog(cvec, A, rhs, lo, hi, method)
        if res.status != 0:
            return StripCert(np.nan, np.nan, None, None, None, None, PA, res.message)
        x = res.x
        dual = -res.ineqlin.marginals[:m]
    phi = np.zeros((K, 16))
    phi[keys_phi // 16, keys_phi % 16] = x[o_phi:o_psi]
    psi = np.zeros(K)
    psi[keys_psi] = x[o_psi:o_psi + len(keys_psi)]      # (the bonus LP's t column comes after psi)
    cert = StripCert(float(x[0]), float(x[1]), phi, psi, x[o_h:o_h + n], dual, PA, "optimal")
    if bonus is not None:
        cert.t = float(x[-1])
    return cert


# ----------------------------------------------------------------------------------------------
# exact slack by maximum cycle mean (compute roadmap G.2)

def _cycle_mean_binary():
    import os
    import subprocess
    root = os.path.join(os.path.dirname(__file__), "..", "..")
    src = os.path.join(root, "csrc", "cycle_mean.c")
    exe = os.path.join(root, "bin", "cycle_mean")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        os.makedirs(os.path.dirname(exe), exist_ok=True)
        subprocess.run(["cc", "-O3", "-o", exe, src, "-lm"], check=True)
    return exe


def exact_slack(product: Product, phi, denom: int, potentials: bool = False, h0=None, extra_w=None):
    """The exact best slack of the letter potentials ``phi`` (array (K, 16), rounded to multiples of
    1/denom): the maximum cycle mean of the product graph with weights
    w(e) = denom chi(e) - phi(k', bot) + phi(k, top) [compute roadmap prop:elim], computed by
    csrc/cycle_mean.c (Howard, then an integer Bellman-Ford confirmation).  Returns
    (Fraction eta, certified, extra) with eta in density-excess units; extra holds the vertex
    potentials and tight-edge flags when ``potentials``.  ``h0`` (int64 per vertex, in the units of
    the weights, longest-path sign): a warm start that proves eta <= 0 directly when it is (the
    result is then reported as eta = 0).  ``extra_w`` (int64 per step edge, in the units of the weights): added
    to every weight (the coupling D c(w) of search/strip_g3_exact.py; 2026-12-14)."""
    import os
    import subprocess
    import tempfile
    from fractions import Fraction
    P = product
    ph = np.rint(np.asarray(phi, dtype=float) * denom).astype(np.int64)
    if isinstance(P, ProductArrays):
        TOP, BOT = _topbot()
        st = P.kind == 0
        s_, t_ = P.src[st], P.dst[st]
        c, k, kk, chi = P.c[st], P.k[st], P.kk[st], P.chi[st]
        w_ = np.where(chi != 127, chi.astype(np.int64) * denom, 0) - ph[kk, BOT[c]] + ph[k, TOP[c]]
        if extra_w is not None:
            w_ = w_ + np.asarray(extra_w, dtype=np.int64)
    else:
        s_, t_, w_ = [], [], []
        for (s, t, kind, data) in P.edges:
            if kind != "step":
                continue
            k, kk, c, chi, code = data
            s_.append(s)
            t_.append(t)
            w_.append((chi * denom if chi is not None else 0) - ph[kk, bot(c)] + ph[k, top(c)])
    with tempfile.TemporaryDirectory() as td:
        fin, fout = os.path.join(td, "g.bin"), os.path.join(td, "h.bin")
        with open(fin, "wb") as fh:
            np.array([P.nverts, len(s_)], dtype=np.int64).tofile(fh)
            np.asarray(s_, dtype=np.int32).tofile(fh)
            np.asarray(t_, dtype=np.int32).tofile(fh)
            np.asarray(w_, dtype=np.int64).tofile(fh)
        args = [fout] if potentials or h0 is not None else []
        if h0 is not None:
            fh0 = os.path.join(td, "h0.bin")
            np.asarray(h0, dtype=np.int64).tofile(fh0)
            args.append(fh0)
        r = subprocess.run([_cycle_mean_binary(), fin] + args, capture_output=True, text=True)
        out = r.stdout.split()
        if not out or out[0] == "acyclic":
            return None, True, None
        S, L, flag = int(out[0]), int(out[1]), out[2]
        extra = None
        if potentials:
            raw = np.fromfile(fout, dtype=np.uint8)
            h = raw[:8 * P.nverts].view(np.int64)
            tight = raw[8 * P.nverts:].astype(bool)
            extra = {"h": h, "tight": tight, "edges": (np.asarray(s_), np.asarray(t_), np.asarray(w_)), "S": S, "L": L}
    return Fraction(S, L * denom), flag == "certified", extra


# ----------------------------------------------------------------------------------------------
# the Lean form (GolDensity/StripRegular.lean, structures Cert and Edges)

def lean_form(W, skel: Skeleton, cert: StripCert, denom: int = 1 << 20, eta_override=None,
              max_sweeps=None):
    """An exact certificate in the form of ``StripRegular.Edges`` from a floating (uncoupled) one.
    phi and psi are rounded to multiples of 1/denom and eta is the exactly verified value
    (``verify_exact``, rounded up to the same grid); the vertex potential is recomputed as the
    integer shortest-path distance from the start over the whole reachable product (Bellman-Ford;
    it exists because the rounded LP potential is feasible on every cycle), and C is read off the
    terminal edges.  Returns a dict of integers (all values in units of 1/denom): phi[(k, g)],
    psi[k], eta, C, and h1[(d0, k, kk)], h2[(flag, a, b, k, kk)] on the reachable vertices
    (flag False after two columns, True once an interior window was read)."""
    import math
    assert not getattr(cert, "g", None), "the Lean form covers uncoupled certificates"
    rnd = lambda x: int(round(float(x) * denom))          # noqa: E731
    phi = {(k, g): rnd(cert.phi[k, g]) for k in range(cert.phi.shape[0]) for g in range(16)}
    psi = {k: rnd(cert.psi[k]) for k in range(len(cert.psi))}
    if eta_override is None:
        ev = verify_exact(cert, (), denom)
        eta = math.ceil(ev * denom)
    else:                                    # a target eta (rational): Bellman-Ford decides it exactly
        eta = math.ceil(eta_override * denom)
    P = build_product(W, skel, trim=False)
    # Bellman-Ford, vectorized (Jacobi sweeps with np.minimum.at; exact in int64)
    S_, T_, Wt = [], [], []
    for (s_, t, kind, data) in P.edges:
        if kind != "step":
            continue
        k, kk, c, chi, code = data
        S_.append(s_)
        T_.append(t)
        Wt.append(phi[(kk, bot(c))] - phi[(k, top(c))] + ((eta - chi * denom) if chi is not None else 0))
    S_, T_, Wt = (np.asarray(a, dtype=np.int64) for a in (S_, T_, Wt))
    INF = np.int64(1) << 62
    d = np.full(P.nverts, INF, dtype=np.int64)
    d[0] = 0
    for _ in range(max_sweeps or P.nverts + 2):
        ok = d[S_] < INF
        cand = d[S_[ok]] + Wt[ok]
        old = d.copy()
        np.minimum.at(d, T_[ok], cand)
        if np.array_equal(old, d):
            break
    else:
        raise ValueError("Bellman-Ford did not converge: eta too small for the rounded potentials"
                         + (f" (or more than {max_sweeps} sweeps needed)" if max_sweeps else ""))
    dist = {i: int(d[i]) for i in range(P.nverts) if d[i] < INF}
    h1, h2, C = {}, {}, None
    for v, i in zip(P.verts, range(P.nverts)):
        if i not in dist or v[0] in ("start", "terminal"):
            continue
        if v[0] == "1":
            h1[(v[1], v[2], v[3])] = dist[i]
        else:
            flag = v[0] == "2c"
            h2[(flag, v[1], v[2], v[3], v[4])] = dist[i]
            if flag:
                need = -(dist[i] + psi[v[4]] - psi[v[3]])
                C = need if C is None else max(C, need)
    for d0 in range(64):                     # first letters that begin no window: start weight only
        k, kk = skel.step(0, top(d0)), skel.step(0, bot(d0))
        if not (skel.dead(k) or skel.dead(kk)):
            h1.setdefault((d0, k, kk), phi[(0, bot(d0))] - phi[(0, top(d0))])
    return {"denom": denom, "phi": phi, "psi": psi, "eta": eta, "C": max(C, 0), "h1": h1, "h2": h2}


def check_lean_form(W, skel: Skeleton, F) -> bool:
    """Check the four conditions of ``StripRegular.Edges`` in integers, enumerating them from the
    window set and the skeleton directly (not from the product graph): start (every first letter),
    first (every valid window's first two letters), next (every valid window), term (every vertex
    after an interior window), on the invariant R = the vertices reachable by these steps, with
    transitions into dead skeleton states exempt.  Raises AssertionError on the first failure."""
    D = F["denom"]
    phi, psi, eta, C, h1, h2 = F["phi"], F["psi"], F["eta"], F["C"], F["h1"], F["h2"]
    trip = defaultdict(list)                 # (l, m) -> [r]
    firsts = defaultdict(set)                # l -> {m : some window (l, m, r)}
    for code in map(int, W):
        l, m, r = window_letters(code)
        trip[(l, m)].append(r)
        firsts[l].add(m)
    st, dead = skel.step, skel.dead
    R1, R2 = set(), set()
    for d0 in range(64):                     # start
        k, kk = st(0, top(d0)), st(0, bot(d0))
        if dead(k) or dead(kk):
            continue
        key = (d0, k, kk)
        assert key in h1 and h1[key] <= phi[(0, bot(d0))] - phi[(0, top(d0))], ("start", key)
        R1.add(key)
    todo = []
    for (d0, k, kk) in R1:                   # first
        for d1 in firsts.get(d0, ()):
            k2, kk2 = st(k, top(d1)), st(kk, bot(d1))
            if dead(k2) or dead(kk2):
                continue
            key = (False, d0, d1, k2, kk2)
            assert key in h2 and h2[key] <= h1[(d0, k, kk)] + phi[(kk, bot(d1))] - phi[(k, top(d1))], ("first", key)
            if key not in R2:
                R2.add(key)
                todo.append(key)
    while todo:                              # next
        f, a, b, k, kk = key = todo.pop()
        for d in trip.get((a, b), ()):
            k2, kk2 = st(k, top(d)), st(kk, bot(d))
            if dead(k2) or dead(kk2):
                continue
            nk = (True, b, d, k2, kk2)
            rhs = h2[key] + phi[(kk, bot(d))] - phi[(k, top(d))] + eta - chi_of_letter(b) * D
            assert nk in h2 and h2[nk] <= rhs, ("next", key, nk)
            if nk not in R2:
                R2.add(nk)
                todo.append(nk)
    for key in R2:                           # term
        if key[0]:
            assert -C <= h2[key] + psi[key[4]] - psi[key[3]], ("term", key)
    return True


# ----------------------------------------------------------------------------------------------
# refinement loop (OS prop:cegar)

def _lift(prev, sk, fac, nbase):
    """Warm start for the refined LP (compute roadmap lem:lift): a state of the new skeleton maps to
    the old one by keeping the base components and shortening the factor suffix to the longest
    suffix that is a factor of the old sequences; phi, psi and the vertex potentials are read off the
    old certificate at the image.  Returns a function from variable keys to values (None: unknown)."""
    osk, ofac, oP, oc = prev
    vidx = {v: i for i, v in enumerate(oP.verts)}
    cache = {}

    def proj(k):
        if k in cache:
            return cache[k]
        val = sk.states[k]
        if val == DEAD:
            r = None
        elif fac is None:                     # no factor component (should not happen after it 0)
            r = osk.index.get(val)
        else:
            comps = list(val) if isinstance(val, tuple) and (nbase > 0) else [val]
            if nbase == 0:                    # skeleton is the factor automaton itself (wrapped)
                fstr = val if fac is sk else fac.states[val[-1]]
            else:
                fstr = fac.states[comps[-1]]
            if ofac is None:
                old_val = tuple(comps[:-1]) if nbase > 1 else (comps[0] if nbase == 1 else ())
                r = osk.index.get(old_val) if nbase > 0 else 0
            else:
                fs = tuple(fstr)
                while fs and fs not in ofac.facts:
                    fs = fs[1:]
                fo = ofac.index.get(fs)
                if fo is None:
                    r = None
                elif nbase == 0:
                    r = osk.index.get((fo,))
                else:
                    r = osk.index.get(tuple(comps[:-1]) + (fo,))
        cache[k] = r
        return r

    def warm(key):
        if key == "eta":
            return oc.eta
        if key == "C":
            return oc.C
        if not isinstance(key, tuple):
            return None
        if key[0] == "phi":
            k = proj(key[1])
            return None if k is None else float(oc.phi[k, key[2]])
        if key[0] == "psi":
            k = proj(key[1])
            return None if k is None else float(oc.psi[k])
        if key[0] == "g":
            return getattr(oc, "g", {}).get(key[1:])
        return None
    return warm


def cegar_loop(W, couple, L: int, iters: int, per: int, chosen=None, method: str = "highspy-ipm",
               base=()):
    """Counterexample-guided refinement with factor automata: each iteration solves the LP on the
    current skeleton, decodes the skeleton fake into bands, and adds the ``per`` row-pair sequences
    (tops and bottoms of bands of period <= 3L) whose factor automaton (suffix match, length <= L)
    best separates tops from bottoms.  Yields one record per iteration (the certificate, its exactly
    verified eta, the bands, the sequences chosen so far); ``chosen`` resumes an earlier run.
    ``base``: skeletons run alongside the factor automaton in every iteration (e.g. extension
    skeletons, which prune row pairs that do not extend)."""
    import time as _time
    chosen = [list(map(int, sq)) for sq in (chosen or [])]
    prev = None                              # (skeleton, factor skeleton or None, product, cert)
    for it in range(iters):
        t = _time.time()
        fac = factor_skeleton(chosen, L) if chosen else None
        parts = list(base) + ([fac] if fac is not None else [])
        sk = product_skeleton(*parts) if parts else trivial_skeleton()
        P = build_product(W, sk)
        t1 = _time.time()
        warm = _lift(prev, sk, fac, len(base)) if (prev is not None and method.startswith("pdhg")) else None
        c = solve(W, sk, product=P, couple=couple, method=method, warm=warm)
        prev = (sk, fac, P, c)
        t2 = _time.time()
        bands = fake_cycles(c)
        ev = verify_exact(c, couple)
        rec = {"iteration": it, "K": sk.K, "vertices": P.nverts, "edges": len(P.edges), "eta": c.eta,
               "verified_eta": ev, "bands": bands, "chosen": [list(sq) for sq in chosen], "cert": c,
               "seconds": _time.time() - t, "t_build": t1 - t, "t_solve": t2 - t1}
        if c.eta < 1e-9:
            yield rec
            return
        cands = []
        for w, letters, mc in bands:
            if len(letters) > 3 * L:
                continue
            for sq in ([top(d) for d in letters], [bot(d) for d in letters]):
                if sq not in chosen and sq not in cands:
                    cands.append(sq)
        scored = sorted(((discrepancy(factor_skeleton(chosen + [sq], L), bands), sq) for sq in cands),
                        key=lambda x: -x[0])
        rec["new_discrepancies"] = [s for s, _ in scored[:per]]
        rec["t_score"] = _time.time() - t - rec["seconds"]
        chosen = chosen + [sq for _, sq in scored[:per]]
        rec["chosen_next"] = [list(sq) for sq in chosen]
        yield rec


def extension_skeleton_gen(W, gen: int, direction: str = "up") -> Skeleton:
    """A relaxed depth-1 extension automaton that sees one generation of the added row.  A window
    passes if its projection (generation ``gen`` of all nine cells, and the other generation of the
    middle cell) is the projection of some window of W; the added row is chosen in generation
    ``gen`` only.  Every row pair that extends passes, so pruning with it is sound; using both
    generations (two automata) is weaker than ``extension_skeleton`` but much smaller, because the
    added cells carry one bit instead of two."""
    other = 1 - gen

    def proj(d):                 # column letter bit (r+1) + 3t: keep generation gen, middle of other
        keep = sum(1 << ((r + 1) + 3 * gen) for r in (-1, 0, 1)) | (1 << (1 + 3 * other))
        return d & keep
    ptab = set()
    for code in map(int, W):
        l, m, r = window_letters(code)
        ptab.add((proj(l), proj(m), proj(r)))
    flip = lambda g: ((g & 1) << 1) | ((g >> 1) & 1) | ((g & 4) << 1) | ((g >> 1) & 4)  # noqa: E731

    def col(a, g):               # column letter with added-row bit a in generation gen (other gen 0)
        u0, l0, u1, l1 = g & 1, (g >> 1) & 1, (g >> 2) & 1, (g >> 3) & 1
        d = (u0 << 1) | (l0 << 2) | (u1 << 4) | (l1 << 5)
        return d | (a << (3 * gen))

    def fn(s, g):
        if s == DEAD:
            return DEAD
        if direction == "down":
            g = flip(g)
        n, gp, gc, S_ = s
        out = set()
        if n == 0:
            out = {(None, a) for a in (0, 1)}
        else:
            for (ap, ac) in S_:
                for a in (0, 1):
                    if n >= 2 and (proj(col(ap, gp)), proj(col(ac, gc)), proj(col(a, g))) not in ptab:
                        continue
                    out.add((ac, a))
        if not out:
            return DEAD
        return (min(n + 1, 2), gc, g, frozenset(out))

    return minimize(Skeleton(fn, (0, -1, -1, frozenset()), f"ext1g{gen}{direction}"), f"ext1g{gen}{direction}")


def extension_skeleton_rec(W, depth: int = 1, direction: str = "up", _cache=None) -> Skeleton:
    """``extension_skeleton`` built recursively: a pair (u, l) extends by d rows upward iff some row
    a above makes the rule hold on the interior of u and the pair (a, u) extends by d - 1 rows.
    State: (letters read, last two pair letters, set of (previous a, current a, state of the
    minimized depth-(d - 1) automaton on the pairs (a, u))).  Same language as the direct
    construction, but the sets stay small because the inner automaton is minimized."""
    if _cache is None:
        _cache = {}
    if depth == 1:
        return extension_skeleton_np(W, 1, direction)
    key = (depth, id(W))
    inner = _cache.get(key)
    if inner is None:
        inner = extension_skeleton_rec(W, depth - 1, "up", _cache)
        _cache[key] = inner
    tab = np.zeros(1 << 18, dtype=bool)
    for code in map(int, W):
        l, m, r = window_letters(code)
        tab[(l << 12) | (m << 6) | r] = True
    flip = lambda g: ((g & 1) << 1) | ((g >> 1) & 1) | ((g & 4) << 1) | ((g >> 1) & 4)  # noqa: E731
    # transition table of the (minimized) inner automaton; dead = -1
    order, idx = [0], {0: 0}
    i = 0
    while i < len(order):
        k = order[i]
        i += 1
        for gg in range(16):
            n2 = inner.step(k, gg)
            if not inner.dead(n2) and n2 not in idx:
                idx[n2] = len(order)
                order.append(n2)
    KI = len(order)
    T = np.full((KI, 16), -1, dtype=np.int64)
    for k in order:
        for gg in range(16):
            n2 = inner.step(k, gg)
            if not inner.dead(n2):
                T[idx[k], gg] = idx[n2]
    X = np.arange(4, dtype=np.int64)

    def l3(a, g):        # column letter (rows a, u, l) of added-row values a (gen0 | gen1 << 1)
        u0, l0, u1, l1 = g & 1, (g >> 1) & 1, (g >> 2) & 1, (g >> 3) & 1
        return (a & 1) | (u0 << 1) | (l0 << 2) | (((a >> 1) & 1) << 3) | (u1 << 4) | (l1 << 5)

    def pair_au(a, g):   # row-pair letter of (a, u)
        return (a & 1) | ((g & 1) << 1) | (((a >> 1) & 1) << 2) | (((g >> 2) & 1) << 3)

    def fn(s, g):        # elements encoded as (ap * 4 + ac) * KI + k
        if s == DEAD:
            return DEAD
        if direction == "down":
            g = flip(g)
        n, gp, gc, codes = s
        if n == 0:
            k2 = T[0, pair_au(X, g)]
            ok = k2 >= 0
            out = (X[ok] * KI + k2[ok])                     # ap = 0 placeholder
        else:
            arr = np.frombuffer(codes, dtype=np.int64)
            k = arr % KI
            ac = (arr // KI) % 4
            ap = arr // (KI * 4)
            k2 = T[k[:, None], pair_au(X[None, :], g)]
            ok = k2 >= 0
            if n >= 2:
                ok &= tab[(l3(ap, gp)[:, None] << 12) | (l3(ac, gc)[:, None] << 6) | l3(X, g)[None, :]]
            ii, jj = np.nonzero(ok)
            out = (ac[ii] * 4 + X[jj]) * KI + k2[ii, jj]
        out = np.unique(out)
        if len(out) == 0:
            return DEAD
        return (min(n + 1, 2), gc, g, out.astype(np.int64).tobytes())

    return minimize(Skeleton(fn, (0, -1, -1, b""), f"ext{depth}{direction}"), f"ext{depth}{direction}")


def extension_skeleton_c(W, depth: int) -> Skeleton:
    """``extension_skeleton_np(W, depth, "up")`` built by csrc/ext_automaton.c (subset construction
    and Moore minimization in C); the same minimal automaton, much faster at depth >= 3."""
    import os
    import subprocess
    import tempfile
    root = os.path.join(os.path.dirname(__file__), "..", "..")
    # ext_automaton2 (S.6a, 2026-12-10): fingerprinted raw states, subsets freed once explored, and
    # 256-bit next-column masks; the same automaton as csrc/ext_automaton.c (byte-identical output on
    # union I depth 4), 30x less memory and 32x faster
    src = os.path.join(root, "csrc", "ext_automaton2.c")
    exe = os.path.join(root, "bin", "ext_automaton2")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        os.makedirs(os.path.dirname(exe), exist_ok=True)
        subprocess.run(["cc", "-O3", "-o", exe, src], check=True)
    wl = np.zeros(1 << 18, dtype=np.uint8)
    for code in map(int, W):
        l, m, r = window_letters(code)
        wl[(l << 12) | (m << 6) | r] = 1
    # EXT_CACHE_DIR (2026-12-12): keep built automata on disk, named by the window table's hash and the
    # depth (the 69-class depth-6 automaton takes hours); a file there is used as is
    cache_dir = os.environ.get("EXT_CACHE_DIR")
    fc = None
    if cache_dir:
        import hashlib
        fc = os.path.join(cache_dir, f"ext{depth}_{hashlib.sha1(wl.tobytes()).hexdigest()[:16]}.bin")
    if fc and os.path.exists(fc):
        raw = np.fromfile(fc, dtype=np.int32)
    else:
        with tempfile.TemporaryDirectory() as td:
            fw, fo = os.path.join(td, "wl.bin"), os.path.join(td, "aut.bin")
            wl.tofile(fw)
            subprocess.run([exe, fw, str(depth), fo], check=True, capture_output=True)
            raw = np.fromfile(fo, dtype=np.int32)
        if fc:
            os.makedirs(cache_dir, exist_ok=True)
            raw.tofile(fc + ".tmp")
            os.replace(fc + ".tmp", fc)
    K, start = int(raw[0]), int(raw[1])
    tab = raw[2:].reshape(K, 16)

    def fn(s, g):
        if s == DEAD:
            return DEAD
        t = int(tab[s, g])
        return DEAD if t < 0 else t
    return Skeleton(fn, start, f"ext{depth}up")


_EXT_CACHE = {}


def extension_skeleton(W, depth: int = 1, direction: str = "up") -> Skeleton:
    """Row pairs that extend by ``depth`` rows (see ``extension_skeleton_py`` for the definition and
    the soundness argument).  Depth 1: ``extension_skeleton_np``; deeper: the C construction
    ``extension_skeleton_c`` (the same minimal automaton as the numpy and recursive versions, checked
    at depths 2 and 3 on A3 and the 69 classes).  The
    downward automaton is the upward one read on vertically flipped letters (W is flip-symmetric),
    and the upward one is cached per window set."""
    key = (np.asarray(W).tobytes(), depth)
    up = _EXT_CACHE.get(key)
    if up is None:
        up = extension_skeleton_np(W, depth, "up") if depth <= 1 else extension_skeleton_c(W, depth)
        _EXT_CACHE[key] = up
    if direction == "up":
        return up
    flip = lambda g: ((g & 1) << 1) | ((g >> 1) & 1) | ((g & 4) << 1) | ((g >> 1) & 4)  # noqa: E731
    return Skeleton(lambda v, g: DEAD if v == DEAD else up.states[up.step(up.index[v], flip(g))],
                    up.states[0], f"ext{depth}down")

