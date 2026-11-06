"""V4 (ROADMAP, impossibility plan): does the closing layer of large patches stay bounded?

An n x n patch (cells -n/2 .. n/2 - 1 in both directions) of a density-1/2 configuration is pinned
inside Q(R) with the dead background on Q(R + 2) minus Q(R) and both equations on Q(R + 1), as in
close_radius.py.  Closing into dead is monotone in R (pad a closure with dead cells), so R is found
by doubling and bisection, each SAT call with a wall-time budget (CaDiCaL conflict budget in
chunks).  Layer = R - (n - 1) / 2.  A layer bounded in n would make every patch of these media
closable at bounded cost (Delta_2 approached by tori; ROADMAP V4, logic only).
Patches: vstripes, dvstripes (double stripes), and a density-1/2 cycle of family (7,4)
(logs/famtight/cyc_A1_74.bin; the longest cycle, or CYC=period, index 0 of its word).
usage (from search/gadget): [TLIM=1200] [CYC=period] python3 closing_layer.py vstripes|dvstripes|fam74 [NMAX]"""
import os
import sys
import time
import numpy as np
sys.path.insert(0, os.path.abspath('..'))
import p2sat as ps

TLIM = float(os.environ.get('TLIM', '1200'))


def patch_fn(kind):
    if kind in ps.BACKGROUNDS:
        G = ps.BACKGROUNDS[kind]
        _, qy, qx = G.shape
        return lambda t, x, y: int(G[t, y % qy, x % qx])
    from close_patches import oscillators
    a, b = 7, 4
    osc = oscillators(a, b, '../logs/famtight/cyc_A1_74.bin')
    per = int(os.environ.get('CYC', '0'))
    x, y = max(osc, key=lambda p: len(p[0])) if not per else next(p for p in osc if len(p[0]) == per)
    L = len(x)
    print(f"family (7,4): cycle of period {L}, density {(x.sum() + y.sum()) / (2 * L):.4f}", flush=True)
    return lambda t, i, j: int((x if t == 0 else y)[(b * i - a * j) % L])


def closes(f, n, R, deadline):
    m = ps.Model()
    m.free(ps.Q(R))
    m.fix_background(ps.BACKGROUNDS['dead'], ps.ring(R, R + 2))
    m.constrain(ps.Q(R + 1))
    h = n // 2
    assume = {(t, x, y): f(t, x, y) for t in (0, 1) for x in range(-h, n - h) for y in range(-h, n - h)}
    a = m.assumptions(assume)
    S = m._solver()
    while True:
        S.conf_budget(20000)
        r = S.solve_limited(assumptions=a)
        if r is not None:
            if r:
                W = m.pattern(-R - 2, R + 2, -R - 2, R + 2)
                assert ps.check_patch(W, 1)
            m.close()
            return r
        if time.time() > deadline:
            m.close()
            return None


def main():
    kind = sys.argv[1]
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    f = patch_fn(kind)
    for n in range(4, nmax + 1, 2):
        t0 = time.time()
        deadline = t0 + TLIM
        lo = n // 2                      # Q(lo) contains the patch; lo - 1 is the largest R known not to close
        lo_bad = lo - 1
        R, hi = lo, None
        unknown = False
        while hi is None:                # doubling
            r = closes(f, n, R, deadline)
            if r is None:
                unknown = True
                break
            if r:
                hi = R
            else:
                lo_bad = R
                R = R + max(2, (R - lo + 2))
        while not unknown and hi - lo_bad > 1:
            mid = (lo_bad + hi) // 2
            r = closes(f, n, mid, deadline)
            if r is None:
                unknown = True
                break
            if r:
                hi = mid
            else:
                lo_bad = mid
        dt = time.time() - t0
        if unknown:
            print(f"{kind} n = {n}: closing radius in ({lo_bad}, {hi if hi is not None else '?'}] "
                  f"(time limit {TLIM:.0f}s reached)", flush=True)
            break
        print(f"{kind} n = {n}: closing radius {hi}, layer {hi - (n - 1) / 2:.1f} ({dt:.0f}s)", flush=True)


if __name__ == '__main__':
    main()
