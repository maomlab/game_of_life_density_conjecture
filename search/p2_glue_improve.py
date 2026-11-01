"""Glue experiment G4 (ROADMAP): is glue locally improvable?

For each glue pattern of the optimal pseudo-measure on the cols x rows pair window, take the densest
period-2 orbit on a torus with at most NMAX cells that contains it (p2_glue_torus.torus), unfold it to
the plane, and refill the ball around the glue occurrence at the origin: the window enlarged by R
cells (the interior I) is re-optimized with the two rings around it fixed, both phases, the
period-2 rule imposed on I and on the inner ring (whose neighbourhoods lie in I and the two rings),
and the number of live cells of I as objective.  Since the rings are fixed, every refill is a valid
local surgery of the plane configuration.  The script reports whether the occurrence can be
replaced by a strictly denser filling, and whether the best filling keeps a glue window at the
origin.  If, for every boundary, glue were strictly suboptimal at some radius, a density-maximizing
invariant measure would give glue frequency 0 and the glue-free certificate would bound it by 1/2.
usage: [JOBS=10] [NMIN=9] python3 p2_glue_improve.py COLS ROWS NMAX RMAX      (run from search/)"""
import itertools
import os
import sys
import time
from multiprocessing import Pool
import numpy as np
from pysat.solvers import Cadical153
from pysat.card import ITotalizer
from p2_glue_torus import torus, optimum, patterns, W, k, l, DMAX, RULE

NMAX, RMAX = int(sys.argv[3]), int(sys.argv[4])
NMIN = int(os.environ.get('NMIN', '9'))
oi, oj = k // 2, l // 2


def unfold(lat, mod):
    a, b, s = lat
    def x(t, i, j):
        q, r = divmod(j, b)
        return int(mod[t, r, (i - q * s) % a])
    return x


def refill(arg):
    """Current and best number of live cells of the interior of radius R, and the window at the
    origin of the best filling."""
    lat, mod, R = arg
    x = unfold(lat, mod)
    I = [(i, j) for i in range(-oi - R, k - oi + R) for j in range(-oj - R, l - oj + R)]
    Iset = set(I)
    ring1 = [(i, j) for i in range(-oi - R - 1, k - oi + R + 1) for j in range(-oj - R - 1, l - oj + R + 1)
             if (i, j) not in Iset]
    var = {(t, i, j): n + 1 for n, (t, (i, j)) in enumerate(itertools.product((0, 1), I))}
    val = lambda t, i, j: var[(t, i, j)] if (i, j) in Iset else (x(t, i, j) == 1)
    S = Cadical153()
    for (i, j) in I + ring1:
        for t in (0, 1):
            ins = [val(t, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1) if (di, dj) != (0, 0)]
            ins.append(val(t, i, j))
            out = val(1 - t, i, j)
            free = sorted({v for v in ins if not isinstance(v, bool)})
            for bits in itertools.product((0, 1), repeat=len(free)):
                asg = dict(zip(free, bits))
                b = [int(v) if isinstance(v, bool) else asg[v] for v in ins]
                o = RULE[b[8]][sum(b[:8])]
                cl = [-v if bb else v for v, bb in asg.items()]
                if isinstance(out, bool):
                    if int(out) != o:
                        assert cl, "the fixed rings violate the rule"
                        S.add_clause(cl)
                else:
                    S.add_clause(cl + [out if o else -out])
    cur = sum(x(t, i, j) for t in (0, 1) for (i, j) in I)
    lits = list(var.values())
    tot = ITotalizer(lits=[-v for v in lits], ubound=len(lits), top_id=len(var))
    for cl in tot.cnf.clauses:
        S.add_clause(cl)
    assert S.solve(assumptions=[var[(t, i, j)] if x(t, i, j) else -var[(t, i, j)] for (t, i, j) in var])
    m = S.get_model()
    dead = sum(1 for v in lits if m[v - 1] < 0)
    while dead > 0 and S.solve(assumptions=[-tot.rhs[dead - 1]]):
        m = S.get_model()
        dead = sum(1 for v in lits if m[v - 1] < 0)
    code = sum(int(m[var[(t, i, j)] - 1] > 0) << n for n, (i, j, t) in enumerate(W))
    S.delete()
    return cur, len(lits) - dead, code


def torus_models(arg):
    return torus(arg, models=True)


if __name__ == '__main__':
    t0 = time.time()
    pats, mu = optimum()
    G, _ = patterns(k, l, 32)
    gen = set((G.astype(np.int64) << np.arange(len(W), dtype=np.int64)).sum(axis=1).tolist())
    half = k * l
    def is_glue(c):
        lo, hi = c & ((1 << half) - 1), c >> half
        return c not in gen and lo != hi and (lo ^ hi) != (1 << half) - 1
    sup = np.where(mu > 0)[0]
    glue = [int(pats[i]) for i in sup if int(pats[i]) not in gen]
    lat = [(a, n // a, s) for n in range(NMIN, NMAX + 1) for a in range(1, n + 1) if n % a == 0 for s in range(a)]
    best = [(DMAX + 1, None, None) for _ in glue]
    with Pool(int(os.environ.get('JOBS', '10'))) as pool:
        for L, (n, d, mods) in zip(lat, pool.imap(torus_models, [(L, glue) for L in lat], chunksize=4)):
            for g in range(len(glue)):
                if d[g] < best[g][0]:
                    best[g] = (d[g], L, mods[g])
        have = [g for g in range(len(glue)) if best[g][1] is not None]
        print(f"{k}x{l}: {len(glue)} glue patterns, {len(have)} with an orbit of deficit <= {DMAX} on tori "
              f"with {NMIN}..{NMAX} cells ({time.time() - t0:.0f}s)", flush=True)
        for R in range(1, RMAX + 1):
            res = pool.map(refill, [(best[g][1], best[g][2], R) for g in have])
            gain = np.array([b_ - c for c, b_, _ in res])
            keep = np.array([is_glue(code) for _, _, code in res])
            print(f"  R={R} (interior {k + 2 * R}x{l + 2 * R}): strictly improvable {int((gain > 0).sum())} of "
                  f"{len(have)} (gain histogram {dict(zip(*np.unique(gain, return_counts=True)))}); the best "
                  f"filling keeps a glue window at the origin in {int(keep.sum())} ({time.time() - t0:.0f}s)",
                  flush=True)
            for g, (c, b_, code) in zip(have, res):
                if b_ == c:
                    d, L, _ = best[g]
                    print(f"    not improvable: glue pattern {g} (code {glue[g]}), orbit of deficit {d} on "
                          f"<({L[0]},0),({L[2]},{L[1]})>", flush=True)
