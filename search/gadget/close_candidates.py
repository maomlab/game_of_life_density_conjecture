"""U2c: the candidates of close_radius.py pushed further.

The classes that extend to Q(REXT) but close into no background by radius RMAX (from
logs/gadget/close_radius.json) get the free extension test up to Q(REXT2) (a late orphan occurs
in no configuration, so it is no candidate) and the closing test up to radius RMAX2 into every
background of p2sat.BACKGROUNDS, all alignments (the double stripes from radius 1, the others from
RMAX + 1).  Every task prints one line per radius.
Output: logs/gadget/close_candidates.json and the classes still open.
usage (from search/gadget): [REXT2=10] [RMAX2=10] [JOBS=8] python3 close_candidates.py"""
import json
import os
import sys
import time
from multiprocessing import Pool
sys.path.insert(0, '..')
import p2sat as ps
from close_radius import pin

REXT2 = int(os.environ.get('REXT2', '10'))
RMAX2 = int(os.environ.get('RMAX2', '10'))
IN = '../logs/gadget/close_radius.json'
OUT = '../logs/gadget/close_candidates.json'


def ext_task(r0, reps):
    res = {c: None for c in reps}
    alive = list(reps)
    for R in range(r0, REXT2 + 1):
        t = time.time()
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
        print(f"  ext R = {R}: {len(alive) - len(nxt)} orphans, {len(nxt)} extend ({time.time() - t:.0f}s)", flush=True)
        alive = nxt
    return 'ext', res


def close_task(name, ox, oy, r0, reps):
    G = ps.BACKGROUNDS[name]
    res = {c: None for c in reps}
    todo = list(reps)
    for R in range(r0, RMAX2 + 1):
        t = time.time()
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
        print(f"  {name} ({ox},{oy}) R = {R}: {len(todo) - len(nxt)} close, {len(nxt)} open ({time.time() - t:.0f}s)", flush=True)
        todo = nxt
        if not todo:
            break
    return (name, ox, oy), res


def run(kind, args):
    return ext_task(*args) if kind == 'ext' else close_task(*args)


def main():
    t0 = time.time()
    rows = json.load(open(IN))
    rext = max(r['ext'] for r in rows.values())
    rmax = max(v for r in rows.values() for v in r['close'].values() if v is not None)
    cand = [int(k, 16) for k, r in rows.items()
            if r['ext'] == rext and all(v is None for v in r['close'].values())]
    print(f"{len(cand)} candidates (extend to Q({rext}), close into no background by radius {rmax}); "
          f"REXT2 = {REXT2}, RMAX2 = {RMAX2}", flush=True)
    tasks = [('ext', (rext + 1, cand))]
    for name, G in ps.BACKGROUNDS.items():
        r0 = rmax + 1 if name in ('dead', 'vstripes', 'hstripes') else 1
        for oy in range(G.shape[1]):
            for ox in range(G.shape[2]):
                tasks.append(('close', (name, ox, oy, r0, cand)))
    with Pool(int(os.environ.get('JOBS', '8'))) as P:
        outs = P.starmap(run, tasks)
    ext, close = None, {}
    for key, res in outs:
        if key == 'ext':
            ext = res
            continue
        for c, R in res.items():
            if R is not None:
                cur = close.setdefault(key[0], {}).get(c)
                close[key[0]][c] = R if cur is None else min(cur, R)
    out = {hex(c): {'ext': ext[c], 'close': {b: close.get(b, {}).get(c) for b in ps.BACKGROUNDS}}
           for c in cand}
    json.dump(out, open(OUT, 'w'), indent=0)
    from collections import Counter
    orph = Counter(r['ext'] for r in out.values() if r['ext'] is not None)
    live = {k: r for k, r in out.items() if r['ext'] is None}
    print(f"late orphans by largest extension radius: {dict(sorted(orph.items()))}; "
          f"{len(live)} extend to Q({REXT2})", flush=True)
    for b in ps.BACKGROUNDS:
        h = Counter(r['close'][b] for r in live.values())
        print(f"  close into {b}: {dict(sorted(h.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))}", flush=True)
    left = [k for k, r in live.items() if all(v is None for v in r['close'].values())]
    print(f"still open (extend to Q({REXT2}), close into no background by radius {RMAX2}): {len(left)}", flush=True)
    print("  " + " ".join(left[:40]), flush=True)
    print(f"total {time.time() - t0:.0f}s", flush=True)


if __name__ == '__main__':
    main()
