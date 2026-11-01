"""Moving defects in a density-1/2 background (roadmap B4).

A moving defect z with velocity w per q generations satisfies F^q(z) = z shifted by w, and agrees
with the background a outside the region R_t = R + floor(t/q) w.  If w is a period of a and q is a
multiple of a's time period, copies of z placed on a sparse sublattice L' of a's period lattice
move in parallel and never meet; with k the order of w modulo L', the result is an oscillator of
period qk.  Its density exceeds 1/2 when the excess per q generations,
    sum_{t<q} sum_{x in R} (z_t(x) - a_t(x)),
is positive.  Stationary defects (w = 0) are the case of defect_sat.py / Prop. 5.4.

SAT encoding in the frame moving with the defect: variables y(t, x) for t < q and x in R = [0,M)^2;
Life steps t -> t+1 inside one period; the last step must produce generation 0 shifted by w; the
background is enforced at every cell whose neighbourhood or output involves R.
usage: moving_defect_sat.py test        (sanity checks: glider, LWSS in the empty background)
       moving_defect_sat.py LOG... [--M 8] [--maxw 2] [--maxq 4] [--timeout 60] [--jobs 6]"""
import argparse
import itertools
import re
import sys
import threading
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153


def life(alive, k):
    return k == 3 or (alive and k == 2)


def run(A, M, q, w, tl=60, extra=1):
    """A(t, i, j) -> 0/1 background with A(t + q) = A(t) and A shifted by w equal to A."""
    pool = IDPool()
    inR = lambda i, j: 0 <= i < M and 0 <= j < M

    def lit(t, i, j):                       # ('v', id) or ('c', value), for 0 <= t < q
        return ('v', pool.id(('y', t, i, j))) if inR(i, j) else ('c', A(t, i, j))

    def out(t, i, j):                       # generation t + 1 at (i, j)
        return lit(t + 1, i, j) if t + 1 < q else lit(0, i - w[0], j - w[1])

    clauses = []
    I = range(min(0, w[0]) - 1, max(M, M + w[0]) + 1)
    J = range(min(0, w[1]) - 1, max(M, M + w[1]) + 1)
    for t in range(q):
        for i in I:
            for j in J:
                ins = [lit(t, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1)]
                o = out(t, i, j)
                vk = [k for k in range(9) if ins[k][0] == 'v']
                if not vk and o[0] == 'c':
                    vals = [x[1] for x in ins]
                    if int(life(vals[4], sum(vals) - vals[4])) != o[1]:
                        return 'BAD-BACKGROUND', 0.0, None
                    continue
                for bits in itertools.product((0, 1), repeat=len(vk)):
                    vals = [x[1] for x in ins]
                    for b, k in zip(bits, vk):
                        vals[k] = b
                    nxt = int(life(vals[4], sum(vals) - vals[4]))
                    cl = [(-ins[k][1] if b else ins[k][1]) for b, k in zip(bits, vk)]
                    if o[0] == 'v':
                        clauses.append(cl + [o[1] if nxt else -o[1]])
                    elif nxt != o[1]:
                        clauses.append(cl)
    ys = [pool.id(('y', t, i, j)) for t in range(q) for i in range(M) for j in range(M)]
    base = sum(A(t, i, j) for t in range(q) for i in range(M) for j in range(M))
    card = CardEnc.atleast(lits=ys, bound=base + extra, vpool=pool, encoding=EncType.seqcounter)
    t0 = time.time()
    with Cadical153(bootstrap_with=clauses + card.clauses) as s:
        timer = threading.Timer(tl, s.interrupt)
        timer.start()
        res = s.solve_limited(expect_interrupt=True)
        timer.cancel()
        if res is None:
            return 'timeout', time.time() - t0, None
        if res:
            model = set(l for l in s.get_model() if l > 0)
            grid = [[[1 if pool.id(('y', t, i, j)) in model else 0 for i in range(M)]
                     for j in range(M)] for t in range(q)]
            return 'SAT', time.time() - t0, grid
        return 'UNSAT', time.time() - t0, None


def sanity():
    empty = lambda t, i, j: 0
    for M, q, w, expect in [(5, 4, (1, 1), 'SAT'), (7, 4, (2, 0), 'SAT'), (6, 4, (2, 2), 'UNSAT'),
                            (4, 2, (1, 0), 'UNSAT')]:
        res, dt, _ = run(empty, M, q, w, tl=120)
        print(f"empty background M={M} q={q} w={w}: {res} (expected {expect}) {dt:.1f}s",
              flush=True)
        assert res == expect


def task(args):
    (a, b, s, st), ph, M, q, w, tl = args
    N, pA = ph[0].shape[0], len(ph)
    A = lambda t, i, j: int(ph[t % pA][j % N, i % N])
    res, dt, grid = run(A, M, q, w, tl)
    return (a, b, s, st, pA, q, w, res, dt, grid)


def main():
    if sys.argv[1:] == ["test"]:
        sanity()
        return
    ap = argparse.ArgumentParser()
    ap.add_argument("logs", nargs="+")
    ap.add_argument("--M", type=int, default=8)
    ap.add_argument("--maxw", type=int, default=2)
    ap.add_argument("--maxq", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--jobs", type=int, default=6)
    args = ap.parse_args()
    import bg_defects as B
    seen, jobs = set(), []
    for path in args.logs:
        for line in open(path):
            m = re.match(r"HALF a=(\d+) b=(\d+) s=(\d+) p=(\d+) state=(\d+)", line)
            if not m:
                continue
            a, b, s, p, st = map(int, m.groups())
            ph = B.orbit(B.torus_to_square(a, b, s, st))
            k = B.key(ph)
            if k in seen:
                continue
            seen.add(k)
            N, pA = ph[0].shape[0], len(ph)
            vecs = [(dx, dy) for dx in range(-args.maxw, args.maxw + 1)
                    for dy in range(-args.maxw, args.maxw + 1) if (dx, dy) != (0, 0)
                    and all(np.array_equal(np.roll(np.roll(g, dy, 0), dx, 1), g) for g in ph)]
            for q in range(pA, args.maxq + 1, pA):
                for w in vecs:
                    if max(abs(w[0]), abs(w[1])) <= q:          # speed of light
                        jobs.append(((a, b, s, st), ph, args.M, q, w, args.timeout))
    print(f"# {len(seen)} backgrounds, {len(jobs)} moving-defect instances", flush=True)
    with ProcessPoolExecutor(args.jobs) as ex:
        for (a, b, s, st, pA, q, w, res, dt, grid) in ex.map(task, jobs, chunksize=4):
            print(f"bg a={a} b={b} s={s} state={st} pA={pA} M={args.M} q={q} w={w}: {res} "
                  f"({dt:.1f}s)", flush=True)
            if grid:
                for t, g in enumerate(grid):
                    print(f"t={t}")
                    for row in g:
                        print("".join("#" if c else "." for c in row))


if __name__ == "__main__":
    main()
