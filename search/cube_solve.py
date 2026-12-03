"""Parallel cube-and-conquer for the box SAT searches (hb_violator_sat, excess_sat), 2026-11-27.

The box problems are symmetric under the 8 symmetries of the square (about the box centre) and the
exchange of the two generations.  The search is split on the states of the centre cell and its four
orthogonal neighbours in both generations (and, for HB, on whether the centre is in Q): one cube per
orbit under that group of 16, since any solution can be moved to one whose cube is the canonical
one.  Each worker builds one incremental CaDiCaL solver and solves its cubes under assumptions.
SAT in any cube: a solution (printed); UNSAT in all: UNSAT for the whole problem.

usage (from search/):
  [MARGIN=k] python3 cube_solve.py hb M [WORKERS]          HB violator in an M x M box (GAP=1)
  [env of hb_violator_sat] python3 cube_solve.py split M|wxL [WORKERS [BUDGET]]   the same with
                                                          killable workers that split slow cubes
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


# ---------------------------------------------------------------------------------------------
# Cube-and-conquer with a time budget per cube and splitting (2026-12-01).  CaDiCaL cannot be
# interrupted through pysat, so each worker is a process that can be killed: a cube that runs past
# its budget is abandoned, and replaced by its 2^k children on the next branching group (the
# children partition the cube, so UNSAT in all leaves is UNSAT for the cube).  Progress is monotone
# across jobs of any length: the open leaves are the state.
# ---------------------------------------------------------------------------------------------

def usable_cpus() -> int:
    """CPUs this process may run on (the job's allocation, not the node's count)."""
    try:
        return len(os.sched_getaffinity(0))
    except AttributeError:
        v = os.environ.get("SLURM_CPUS_PER_TASK", "")
        return int(v) if v.isdigit() else (os.cpu_count() or 4)


def branch_groups(cells, x, q=None):
    """Branching groups in the given cell order: the two generation variables of the cell and its Q
    variable (if any); groups whose variables all occurred earlier (small tori) are dropped."""
    seen, out = set(), []
    for c in cells:
        try:
            g = [x[tuple(c) + (0,)], x[tuple(c) + (1,)]]
        except KeyError:
            continue
        if q is not None:
            try:
                g.append(q[tuple(c)])
            except KeyError:
                pass
        g = [v for v in g if v not in seen]
        if g:
            seen.update(g)
            out.append(g)
    return out


def spiral(centre, cells=None, radius=None):
    """Cells by distance from ``centre`` (cells given, or all offsets within ``radius``)."""
    if cells is None:
        cells = [(int(centre[0]) + a, int(centre[1]) + b) for a in range(-radius, radius + 1)
                 for b in range(-radius, radius + 1)]
    return sorted(set(map(tuple, cells)),
                  key=lambda c: ((c[0] - centre[0]) ** 2 + (c[1] - centre[1]) ** 2, c))


def splitter(groups):
    """split(cube) -> its children on the first group with a variable not in the cube, or None."""
    def split(cube):
        used = {abs(l) for l in cube}
        for g in groups:
            free = [v for v in g if v not in used]
            if free:
                return [list(cube) + [v if b else -v for v, b in zip(free, bits)]
                        for bits in itertools.product((0, 1), repeat=len(free))]
        return None
    return split


def _cube_worker(conn, clauses, extra):
    S = Cadical153(bootstrap_with=clauses)
    while True:
        msg = conn.recv()
        if msg is None:
            return
        tag, cube = msg
        t0 = time.time()
        r = S.solve(assumptions=list(cube) + list(extra))
        conn.send((tag, r, time.time() - t0, S.get_model() if r else None))


def conquer(clauses, extra, open_map, workers, budget, split, deadline=None, log=print,
            save=None, progress_every=900.0):
    """Solve the leaves of ``open_map`` ({key: [cube, ...]}, modified in place: a leaf found UNSAT is
    removed, a leaf past ``budget`` seconds is replaced by ``split(leaf)``) until all are UNSAT, one
    is SAT, or ``deadline`` (epoch seconds).  ``save(open_map, stats)`` is called every
    ``progress_every`` seconds.  Returns ("unsat" | "sat" | "deadline", sat, stats) with
    sat = (key, cube, model)."""
    from collections import deque
    from multiprocessing.connection import wait

    ctx = mp.get_context("fork")
    queue = deque((k, list(c)) for k, cs in open_map.items() for c in cs)
    slots = [None] * max(1, workers)
    stats = {"unsat_leaves": 0, "splits": 0, "killed_seconds": 0.0, "longest_leaf": 0.0}
    t_prog = time.time()

    def spawn():
        a, b = ctx.Pipe()
        p = ctx.Process(target=_cube_worker, args=(b, clauses, extra), daemon=True)
        p.start()
        b.close()
        return {"p": p, "conn": a, "task": None, "t0": 0.0, "budget": budget}

    def kill(s):
        s["p"].kill()
        s["p"].join()
        s["conn"].close()

    def stop_all():
        for i, s in enumerate(slots):
            if s is not None:
                kill(s)
                slots[i] = None

    try:
        while True:
            for i in range(len(slots)):
                if queue and (slots[i] is None or slots[i]["task"] is None):
                    if slots[i] is None:
                        slots[i] = spawn()
                    task = queue.popleft()
                    slots[i].update(task=task, t0=time.time(), budget=budget)
                    slots[i]["conn"].send(task)
            busy = [s for s in slots if s is not None and s["task"] is not None]
            if not busy:
                return "unsat", None, stats
            now = time.time()
            if deadline is not None and now >= deadline:
                return "deadline", None, stats
            nxt = min([s["t0"] + s["budget"] for s in busy] + [t_prog + progress_every, now + 30.0]
                      + ([deadline] if deadline is not None else []))
            ready = wait([s["conn"] for s in busy], timeout=max(0.0, nxt - now))
            for s in busy:
                if s["conn"] in ready:
                    tag, r, dt, model = s["conn"].recv()
                    key, cube = s["task"]
                    s["task"] = None
                    stats["longest_leaf"] = max(stats["longest_leaf"], dt)
                    if r:
                        return "sat", (key, cube, model), stats
                    open_map[key].remove(cube)
                    stats["unsat_leaves"] += 1
            now = time.time()
            for i, s in enumerate(slots):
                if s is None or s["task"] is None or now - s["t0"] < s["budget"]:
                    continue
                key, cube = s["task"]
                kids = split(cube)
                if kids is None:              # nothing left to branch on: let it run
                    s["budget"] = float("inf")
                    continue
                kill(s)
                slots[i] = None
                stats["splits"] += 1
                stats["killed_seconds"] += now - s["t0"]
                lst = open_map[key]
                lst[lst.index(cube):lst.index(cube) + 1] = kids
                queue.extendleft((key, k) for k in reversed(kids))
            if time.time() - t_prog >= progress_every:
                t_prog = time.time()
                nopen = sum(len(v) for v in open_map.values())
                log(f"  {stats['unsat_leaves']} leaves UNSAT, {stats['splits']} splits, {nopen} leaves open "
                    f"({sum(1 for v in open_map.values() if v)} top-level cubes), "
                    f"{sum(1 for s in slots if s is not None and s['task'] is not None)} running")
                if save is not None:
                    save(open_map, stats)
    finally:
        stop_all()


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
    elif kind == "split":                     # HB box or rectangle with killable, splitting workers
        import hb_violator_sat as H
        spec = sys.argv[2]
        workers = int(sys.argv[3]) if len(sys.argv) > 3 else usable_cpus()
        budget = float(sys.argv[4]) if len(sys.argv) > 4 else 600.0
        if 'x' in spec:
            w, L = map(int, spec.split('x'))
            clauses, x, q, W, inner = H.build(w, L)
        else:
            clauses, x, q, W, inner = H.build(int(spec))
        rows = sorted({k[0] for k in x}); cols = sorted({k[1] for k in x})
        centre = ((rows[0] + rows[-1]) / 2, (cols[0] + cols[-1]) / 2)
        if 'x' in spec:                       # a rectangle: no square symmetry, start from one cube
            open_map = {"0": [[]]}
        else:
            open_map = {str(i): [c] for i, c in enumerate(canonical_cubes(x, centre[0], q))}
        # RESUME=file.json: start from the open leaves saved by an earlier run of the same problem
        # (same spec and env); SAVE=file.json: write the open leaves every 15 min (2026-12-03).
        import json
        if os.environ.get("RESUME"):
            with open(os.environ["RESUME"]) as fh:
                saved = json.load(fh)
            assert set(saved["open_map"]) <= set(open_map), "RESUME file is for another problem"
            print(f"resuming from {os.environ['RESUME']} ({saved.get('stats')})", flush=True)
            open_map = {k: [list(c) for c in v] for k, v in saved["open_map"].items() if v}
        save = None
        if os.environ.get("SAVE"):
            def save(om, st, path=os.environ["SAVE"]):
                with open(path + ".tmp", "w") as fh:
                    json.dump({"open_map": om, "stats": st}, fh)
                os.replace(path + ".tmp", path)
        groups = branch_groups(spiral(centre, cells=[k[:2] for k in x]), x, q)
        print(f"HB {spec} (margin {H.K}, gap {H.GAP}): {len(clauses)} clauses, "
              f"{sum(len(v) for v in open_map.values())} cubes, {workers} workers, budget {budget:.0f} s",
              flush=True)
        status, hit, stats = conquer(clauses, [], open_map, workers, budget, splitter(groups), save=save)
        print(f"HB {spec}: {status.upper()} ({stats})", flush=True)
        if status == "sat":
            mdl = set(l for l in hit[2] if l > 0)
            for i in rows:
                print("   ", ''.join('Q' if (i, j) in q and q[(i, j)] in mdl else
                                     'S' if x[(i, j, 0)] in mdl and x[(i, j, 1)] in mdl else
                                     '.' if x[(i, j, 0)] not in mdl and x[(i, j, 1)] not in mdl else
                                     'a' if x[(i, j, 0)] in mdl else 'b' for j in cols))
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
