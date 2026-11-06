"""Option C1: exact capping test by strip transfer graphs (no restriction on the cap's period).

A cut of the periodic configuration C above row y0 can be capped by dead cells within L rows iff the
strip graph of strip_wire.py with w = L free rows, bottom background C aligned so that the rows
y0 - 2, y0 - 1 are its fixed rows, and top background dead, has a bi-infinite walk (the band
windows centred at rows -1 .. L are exactly the equations that the cap must satisfy).  A walk need
not be periodic, so this decides cappability for every cap, of any period or none.
Configurations as in cap_test.py (density-1/2 period-2 orbits on tori of at most MAXN cells, both
vertical orientations, and the stripe backgrounds).
usage (from search/gadget): [MAXN=16] [LMAX=6] python3 cap_exact.py"""
import os
import time
from collections import Counter
import numpy as np
import strip_wire as sw
import p2sat as ps
from cap_test import configs

MAXN = int(os.environ.get('MAXN', '16'))
LMAX = int(os.environ.get('LMAX', '6'))


def cappable(good, C, y0, L):
    bot = ('C', C.astype(np.uint8), 0, y0)
    top = ('dead', ps.BACKGROUNDS['dead'], 0, 0)
    try:
        src, dst, wt, q = sw.build(good, L, bot, top)
    except ValueError:                 # no valid band at any position
        return False
    if len(src) == 0:
        return False
    keep = sw.trim(src, dst)
    return bool(keep.any())


def main():
    t0 = time.time()
    good = sw.good_table()
    hist, per, bad = Counter(), Counter(), []
    nconf = 0
    for name, C in configs():
        nconf += 1
        _, qy, qx = C.shape
        bestcut = None
        for y0 in range(qy):
            best = next((L for L in range(LMAX + 1) if cappable(good, C, y0, L)), None)
            hist[best] += 1
            if best is not None and (bestcut is None or best < bestcut):
                bestcut = best
        per[bestcut] += 1
        if bestcut is None:
            bad.append((name, qy, qx))
    key = lambda kv: (kv[0] is None, kv[0] or 0)
    print(f"{sum(hist.values())} cuts of {nconf} configurations (MAXN = {MAXN}, LMAX = {LMAX}); least cap "
          f"height per cut {dict(sorted(hist.items(), key=key))}; per configuration (best cut) "
          f"{dict(sorted(per.items(), key=key))} ({time.time() - t0:.0f}s)", flush=True)
    print("no cappable cut (name, vertical period, x-period):")
    for b in bad:
        print("  ", b)


if __name__ == '__main__':
    main()
