"""Parallel cube-and-conquer for the box SAT searches (hb_violator_sat, excess_sat), 2026-11-27.

The box problems are symmetric under the 8 symmetries of the square (about the box centre) and the
exchange of the two generations.  The search is split on the states of the centre cell and its four
orthogonal neighbours in both generations (and, for HB, on whether the centre is in Q): one cube per
orbit under that group of 16, since any solution can be moved to one whose cube is the canonical
one.  Each worker builds one incremental CaDiCaL solver and solves its cubes under assumptions.
SAT in any cube: a solution (printed); UNSAT in all: UNSAT for the whole problem.

usage (from search/):
  [MARGIN=k] python3 cube_solve.py hb M [WORKERS]          HB violator in an M x M box (GAP=1)
  [MARGIN=k] python3 cube_solve.py excess N T [WORKERS]    is there an N x N patch with excess >= T?
  [RULE=still] python3 cube_solve.py layer2 R M [WORKERS]  second-layer Hall violation (patch, margin R+3)
  python3 cube_solve.py hbtorus N|RxC|RxC+s [WORKERS]    HB violator on the whole (twisted) torus (Q
                                                          contains the origin; cubes around it)"""
import itertools
import multiprocessing as mp
import os
import sys
import time

from pysat.solvers import Cadical153

_S = None          # per-worker solver
_EXTRA = []        # assumptions added to every cube


def _init(clauses, extra):
    global _S, _EXTRA
    _S = Cadical153(bootstrap_with=clauses)
    _EXTRA = extra


def _solve(item):
    idx, cube = item
    t0 = time.time()
    r = _S.solve(assumptions=list(cube) + _EXTRA)
    model = _S.get_model() if r else None
    return idx, r, time.time() - t0, model


def symmetries(c):
    """The 8 symmetries of the square about the point (c, c) (c may be a half-integer), as maps on
    (i, j)."""
    out = []
    for rot in range(4):
        for refl in (False, True):
            def f(p, rot=rot, refl=refl):
                i, j = 2 * p[0] - 2 * c, 2 * p[1] - 2 * c          # doubled coordinates
                if refl:
                    j = -j
                for _ in range(rot):
                    i, j = j, -i
                return (int(round((i + 2 * c) / 2)), int(round((j + 2 * c) / 2)))
            out.append(f)
    return out


def canonical_cubes(x, centre, q=None):
    """Odd box (integer centre): cubes on the centre cell and its 4 orthogonal neighbours (both
    generations), plus the Q variable of the centre.  Even box (half-integer centre): the central
    2 x 2 block (both generations), plus its 4 Q variables.  One cube per orbit under the square's
    symmetries about the centre and the phase exchange."""
    c = centre
    if float(c).is_integer():
        c = int(c)
        cells = [(c, c), (c - 1, c), (c + 1, c), (c, c - 1), (c, c + 1)]
        qcells = [(c, c)]
    else:
        c0 = int(c - 0.5)
        cells = [(c0, c0), (c0, c0 + 1), (c0 + 1, c0), (c0 + 1, c0 + 1)]
        qcells = cells
    syms = symmetries(c)
    seen, cubes = set(), []
    nq = len(qcells) if q is not None else 0
    for bits in itertools.product((0, 1), repeat=2 * len(cells) + nq):
        val = {(cells[k], t): bits[2 * k + t] for k in range(len(cells)) for t in (0, 1)}
        qv = {qcells[k]: bits[2 * len(cells) + k] for k in range(nq)}
        images = []
        for f in syms:
            for swap in (0, 1):
                img = tuple(val[(f(p), t ^ swap)] for p in cells for t in (0, 1))
                images.append(img + tuple(qv[f(p)] for p in qcells[:nq]))
        key = min(images)
        if key in seen:
            continue
        seen.add(key)
        cube = [x[cells[k] + (t,)] * (1 if key[2 * k + t] else -1) for k in range(len(cells)) for t in (0, 1)]
        cube += [q[qcells[k]] * (1 if key[2 * len(cells) + k] else -1) for k in range(nq)]
        cubes.append(cube)
    return cubes


def _plain_cubes(x, q):
    """Cubes on the origin and its 4 orthogonal neighbours (both generations) and the origin's Q
    variable, without symmetry reduction (for tori whose symmetry group is smaller)."""
    cells = [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)]
    out = []
    for bits in itertools.product((0, 1), repeat=2 * len(cells)):
        out.append([x[cells[k] + (t,)] * (1 if bits[2 * k + t] else -1) for k in range(len(cells)) for t in (0, 1)])
    return out


def run(clauses, cubes, extra, workers, label):
    t0 = time.time()
    print(f"{label}: {len(clauses)} clauses, {len(cubes)} cubes, {workers} workers", flush=True)
    ctx = mp.get_context("fork")
    done = 0
    with ctx.Pool(workers, initializer=_init, initargs=(clauses, extra)) as pool:
        for idx, r, dt, model in pool.imap_unordered(_solve, list(enumerate(cubes))):
            done += 1
            if r:
                print(f"{label}: SAT in cube {idx} ({dt:.0f}s; {time.time() - t0:.0f}s total)", flush=True)
                pool.terminate()
                return True, model
            if done % max(1, len(cubes) // 20) == 0 or dt > 600:
                print(f"  {done}/{len(cubes)} cubes UNSAT ({time.time() - t0:.0f}s; last cube {dt:.0f}s)", flush=True)
    print(f"{label}: UNSAT in all {len(cubes)} cubes ({time.time() - t0:.0f}s)", flush=True)
    return False, None


if __name__ == '__main__':
    kind = sys.argv[1]
    if kind == "hb":
        import hb_violator_sat as H
        m = int(sys.argv[2])
        workers = int(sys.argv[3]) if len(sys.argv) > 3 else 8
        clauses, x, q, W, inner = H.build(m)
        centre = (W - 1) / 2
        cubes = canonical_cubes(x, centre, q)
        res, model = run(clauses, cubes, [], workers, f"HB violator, {m} x {m} box, margin {H.K}")
        if res:
            mdl = set(l for l in model if l > 0)
            for i in range(W):
                print("   ", ''.join(('S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else
                                     '.' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl else
                                     'a' if x[(i, j, 0)] in mdl else 'b') if (i, j) not in q or q[(i, j)] not in mdl
                                    else 'Q' for j in range(W)))
    elif kind == "hbtorus":
        import hb_violator_sat as H
        spec = sys.argv[2]                    # N, or RxC, or RxC+s (shear s)
        workers = int(sys.argv[3]) if len(sys.argv) > 3 else 8
        shear = int(spec.split('+')[1]) if '+' in spec else 0
        dims = spec.split('+')[0]
        N, Cc = (map(int, dims.split('x')) if 'x' in dims else (int(dims), int(dims)))

        def cellw(i, j):
            k, i0 = divmod(i, N)
            return i0, (j - k * shear) % Cc

        class Wrap(dict):                     # cells around the origin, on the twisted torus
            def __init__(self, d):
                super().__init__(); self.d = d

            def __getitem__(self, k):
                return self.d[cellw(k[0], k[1]) + tuple(k[2:])]

        clauses, x, q = H.build_torus(N, Cc, shear)
        # the square's symmetries are symmetries of the problem only on square, unsheared tori
        cubes = canonical_cubes(Wrap(x), 0, Wrap(q)) if (N == Cc and shear == 0) else \
            [[c] for c in []] or _plain_cubes(Wrap(x), Wrap(q))
        res, model = run(clauses, cubes, [], workers, f"HB violator, whole torus {spec}")
        if res:
            mdl = set(l for l in model if l > 0)
            for i in range(N):
                print("   ", ''.join(('Q' if q[(i, j)] in mdl else '') or
                                     ('S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else
                                      '.' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl else
                                      'a' if x[(i, j, 0)] in mdl else 'b') for j in range(Cc)))
    elif kind == "layer2":                    # second-layer Hall test (RULE env as in layer2_sat)
        import layer2_sat as L2
        R, M = int(sys.argv[2]), int(sys.argv[3])
        workers = int(sys.argv[4]) if len(sys.argv) > 4 else 8
        tab = L2.rule_tables() if L2.STILL is None else None
        clauses, x, X, W = L2.build(R, M, tab)
        c0 = (W - 2) // 2                     # cubes on the central 2 x 2 cells, both generations
        cells = [(c0, c0), (c0, c0 + 1), (c0 + 1, c0), (c0 + 1, c0 + 1)]
        cubes = [[x[cells[k] + (t,)] * (1 if bits[2 * k + t] else -1) for k in range(4) for t in (0, 1)]
                 for bits in itertools.product((0, 1), repeat=8)]
        res, model = run(clauses, cubes, [], workers, f"layer 2, R = {R}, X in a {M} x {M} box")
    elif kind == "excess":
        import excess_sat as E
        n, T = int(sys.argv[2]), int(sys.argv[3])
        workers = int(sys.argv[4]) if len(sys.argv) > 4 else 8
        clauses, x, W, inner, assume, tot = E.build_excess(n)
        centre = (W - 1) / 2
        cubes = canonical_cubes(x, centre)
        res, model = run(clauses, cubes, assume(T), workers, f"excess >= {T}, {n} x {n} box, margin {E.K}")
        if res:
            for r in E.picture(W, x, set(l for l in model if l > 0)):
                print("   ", r)
