"""Forcing probe (ROADMAP U2): can every 3x3 pair window be closed off into a background?

For each symmetry class of admissible 3x3 pair windows (3103 classes; representative pinned on
Q(1) = [-1, 1]^2):
  ext     the largest R <= REXT such that the pin extends to a period-2 patch on Q(R) (both Life
          equations at every centre of Q(R-1)); below REXT the pin is a period-2 orphan
  close   for each background (dead, vertical stripes, horizontal stripes; every alignment), the
          least R <= RMAX such that the pin extends to a configuration of the whole plane equal to
          the background outside Q(R) (variables on Q(R), background fixed on Q(R+2), equations at
          every centre of Q(R+1)); min over alignments
  deficit for the density-1/2 stripe backgrounds, the least deficit (background live cell-phases
          minus live cell-phases inside Q(RMAX)) of a closure at radius RMAX.  A negative deficit
          would be a counterexample (closed defects tile the plane periodically).
A pin that extends far but closes into no background is a candidate unterminable structure; if
every extendable pin closed within a computable radius, pinned extension would be decidable.
Output: logs/gadget/close_radius.json (per class) and a summary.
usage (from search/gadget): [REXT=6] [RMAX=6] [JOBS=6] [DEFICIT=1] [OUT=...] python3 close_radius.py"""
import json
import os
import sys
import time
from multiprocessing import Pool
import numpy as np
from pysat.card import ITotalizer
sys.path.insert(0, '..')
import p2sat as ps

REXT = int(os.environ.get('REXT', '6'))
RMAX = int(os.environ.get('RMAX', '6'))
DEFICIT = int(os.environ.get('DEFICIT', '1'))
OUT = os.environ.get('OUT', '../logs/gadget/close_radius.json')


def pin(code):
    return {(t, i - 1, j - 1): (code >> (t * 9 + 3 * j + i)) & 1
            for t in (0, 1) for j in range(3) for i in range(3)}


def classes():
    os.chdir('..')
    from p2_family_core import tables
    from p2_glue_vocab import canon_table
    _, ok, adm = tables()
    ok2 = ok.copy()
    ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
    canon = canon_table()
    os.chdir('gadget')
    reps = np.unique(canon[np.flatnonzero(adm)])
    return [int(c) for c in reps], {int(c): bool(ok2[c]) for c in reps}


def ext_task(reps):
    """Largest extension radius per class (monotone: orphans at R stay orphans)."""
    res = {c: REXT for c in reps}
    alive = list(reps)
    for R in range(2, REXT + 1):
        m = ps.Model()
        m.free(ps.Q(R))
        m.constrain(ps.Q(R - 1))
        nxt = []
        for c in alive:
            if m.solve(pin(c)):
                nxt.append(c)
            else:
                res[c] = R - 1
        m.close()
        alive = nxt
    return 'ext', res


def close_task(args):
    name, ox, oy, reps = args
    G = ps.BACKGROUNDS[name]
    res = {c: None for c in reps}
    todo = list(reps)
    for R in range(1, RMAX + 1):
        m = ps.Model()
        m.free(ps.Q(R))
        m.fix_background(G, ps.ring(R, R + 2), ox, oy)
        m.constrain(ps.Q(R + 1))
        nxt = []
        for c in todo:
            if m.solve(pin(c)):
                res[c] = R
            else:
                nxt.append(c)
        m.close()
        todo = nxt
    return (name, ox, oy), res


def deficit_task(args):
    """Least deficit of a closure into the background at radius RMAX (stripe backgrounds)."""
    name, ox, oy, reps = args
    G = ps.BACKGROUNDS[name]
    R = RMAX
    m = ps.Model()
    m.free(ps.Q(R))
    m.fix_background(G, ps.ring(R, R + 2), ox, oy)
    m.constrain(ps.Q(R + 1))
    cells = sorted(ps.Q(R))
    bg_live = sum(int(G[t, (y + oy) % G.shape[1], (x + ox) % G.shape[2]]) for (x, y) in cells for t in (0, 1))
    dead = [-m.var[(t, x, y)] for (x, y) in cells for t in (0, 1)]
    tot = ITotalizer(lits=dead, ubound=len(dead), top_id=m.nv)
    m.nv = tot.top_id
    for cl in tot.cnf.clauses:
        m.add(cl)
    bg_dead = 2 * len(cells) - bg_live
    res = {}
    for c in reps:
        a = m.assumptions(pin(c))
        if a is None or not m.solve(pin(c)):
            res[c] = None
            continue
        # deficit = dead - bg_dead; find the least number of dead cell-phases by bisection
        lo, hi = 0, sum(1 for l in dead if m._solver().get_model()[abs(l) - 1] < 0)
        while lo < hi:
            mid = (lo + hi) // 2
            if m._solver().solve(assumptions=a + [-tot.rhs[mid]]):      # at most mid dead
                hi = sum(1 for l in dead if m._solver().get_model()[abs(l) - 1] < 0)
            else:
                lo = mid + 1
        res[c] = lo - bg_dead
    m.close()
    return ('deficit', name, ox, oy), res


def main():
    t0 = time.time()
    reps, allowed = classes()
    print(f"{len(reps)} classes of admissible 3x3 pair windows ({sum(allowed.values())} in A2); "
          f"REXT = {REXT}, RMAX = {RMAX}", flush=True)
    tasks = [('ext', reps)]
    for name in ('dead', 'vstripes', 'hstripes'):
        G = ps.BACKGROUNDS[name]
        for oy in range(G.shape[1]):
            for ox in range(G.shape[2]):
                tasks.append(('close', (name, ox, oy, reps)))
                if name != 'dead' and DEFICIT:
                    tasks.append(('deficit', (name, ox, oy, reps)))
    fn = {'ext': ext_task, 'close': close_task, 'deficit': deficit_task}
    with Pool(int(os.environ.get('JOBS', '6'))) as P:
        outs = P.starmap(run, [(k, a) for k, a in tasks])
    ext = None
    close, deficit = {}, {}
    for key, res in outs:
        if key == 'ext':
            ext = res
        elif key[0] == 'deficit':
            for c, d in res.items():
                if d is not None:
                    deficit.setdefault(key[1], {}).setdefault(c, d)
                    deficit[key[1]][c] = min(deficit[key[1]][c], d)
        else:
            for c, R in res.items():
                if R is not None:
                    cur = close.setdefault(key[0], {}).get(c)
                    close[key[0]][c] = R if cur is None else min(cur, R)
    rows = {}
    for c in reps:
        rows[hex(c)] = {'A2': allowed[c], 'ext': ext[c],
                        'close': {b: close.get(b, {}).get(c) for b in ('dead', 'vstripes', 'hstripes')},
                        'deficit': {b: deficit.get(b, {}).get(c) for b in ('vstripes', 'hstripes')}}
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(rows, open(OUT, 'w'), indent=0)
    summary(rows)
    print(f"total {time.time() - t0:.0f}s", flush=True)


def run(kind, args):
    t = time.time()
    out = {'ext': ext_task, 'close': close_task, 'deficit': deficit_task}[kind](args)
    print(f"  task {kind} {args[:3] if kind != 'ext' else ''} done ({time.time() - t:.0f}s)", flush=True)
    return out


def summary(rows):
    from collections import Counter
    for grp, sel in (('A2', True), ('not A2', False)):
        R = [r for r in rows.values() if r['A2'] == sel]
        orph = Counter(r['ext'] for r in R if r['ext'] < REXT)
        ext = [r for r in R if r['ext'] == REXT]
        print(f"{grp}: {len(R)} classes; orphans by largest extension radius {dict(sorted(orph.items()))}; "
              f"{len(ext)} extend to Q({REXT})", flush=True)
        for b in ('dead', 'vstripes', 'hstripes'):
            cr = Counter(r['close'][b] for r in ext)
            print(f"  close into {b}: radius histogram {dict(sorted(cr.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))}", flush=True)
        anyc = sum(1 for r in ext if any(v is not None for v in r['close'].values()))
        print(f"  close into some background: {anyc} of {len(ext)}; none (candidates): {len(ext) - anyc}", flush=True)
        for b in ('vstripes', 'hstripes'):
            d = Counter(r['deficit'][b] for r in ext if r['deficit'][b] is not None)
            print(f"  least deficit in {b} at radius {RMAX}: {dict(sorted(d.items()))}", flush=True)
        both = [min(v for v in r['deficit'].values() if v is not None) for r in ext
                if any(v is not None for v in r['deficit'].values())]
        print(f"  least deficit in either stripe background: {dict(sorted(Counter(both).items()))}", flush=True)


if __name__ == '__main__':
    main()
