"""Option C1 (ROADMAP "Toward a full proof"): can every horizontal cut be capped by dead cells?

Capping a configuration x above row y0 within L rows: a period-2 configuration x' equal to x on the
rows < y0 and dead on the rows >= y0 + L, both Life equations everywhere (only rows y0 - 1 .. y0 + L
can fail: the rows below keep their neighbourhoods).  If every cut of every configuration can be
capped (above and, by the vertical flip, below) within a bounded L, a horizontal strip of n rows of
any configuration becomes a vertically periodic configuration of period n + O(L) with nearly the
same density, so density <= 1/2 for all vertical periods would give the conjecture.
Test: x runs over periodic configurations (the density-1/2 period-2 orbits on tori of at most MAXN
cells from the exhaustive enumeration, both vertical orientations, and the stripe backgrounds); for
each cut row y0 (one vertical period) the least L <= LMAX with a cap of x-period dividing lcm(q, QBASE)
(q = x-period of x), with cap period Q = lcm(q, QBASE) (QBASE=12: caps of any period dividing it), by SAT on the cylinder (gadget/p2sat.py, x taken mod the cap period).
usage (from search/gadget): [MAXN=32] [LMAX=8] [QBASE=12] python3 cap_test.py"""
import os
import sys
import time
from collections import Counter
from math import gcd
import numpy as np
sys.path.insert(0, '..')
import p2sat as ps

MAXN = int(os.environ.get('MAXN', '32'))
LMAX = int(os.environ.get('LMAX', '8'))
QBASE = int(os.environ.get('QBASE', '12'))


class Cyl(ps.Model):
    """Model on a cylinder: x is taken mod Q."""
    def __init__(self, Q):
        super().__init__()
        self.Q = Q

    def lit(self, t, x, y):
        return super().lit(t, x % self.Q, y)


def life_torus(Z):
    n = sum(np.roll(np.roll(Z, dj, 0), di, 1) for dj in (-1, 0, 1) for di in (-1, 0, 1)) - Z
    return ((n == 3) | ((Z == 1) & (n == 2))).astype(np.uint8)


def configs():
    for name, G in ps.BACKGROUNDS.items():
        yield name, G
    cwd = os.getcwd()
    os.chdir('..')
    from p2_coboundary import orbits, unfold
    found = list(orbits(MAXN, (2,)))
    os.chdir(cwd)
    for a, b, s, x in found:
        qx = a
        qy = b * a // gcd(a, s) if s else b
        Z0 = unfold(a, b, s, x, max(qx, qy))[:qy, :qx]
        Z1 = life_torus(Z0)
        if not np.array_equal(life_torus(Z1), Z0) or np.array_equal(Z1, Z0):
            continue
        C = np.stack([Z0, Z1])
        yield f"<({a},0),({s},{b})>", C
        yield f"<({a},0),({s},{b})> flipped", C[:, ::-1, :]


def cap(C, y0, L, Q):
    _, qy, qx = C.shape
    m = Cyl(Q)
    cells = [(x, y) for x in range(Q) for y in range(y0 - 2, y0 + L + 2)]
    m.free([(x, y) for x in range(Q) for y in range(y0, y0 + L)])
    for x in range(Q):
        for t in (0, 1):
            for y in (y0 - 2, y0 - 1):
                m.fix(t, x, y, int(C[t, y % qy, x % qx]))
            for y in (y0 + L, y0 + L + 1):
                m.fix(t, x, y, 0)
    m.constrain([(x, y) for x in range(Q) for y in range(y0 - 1, y0 + L + 1)])
    ok = m.solve({})
    m.close()
    return ok


def main():
    t0 = time.time()
    hist, worst, n = Counter(), [], 0
    per = Counter()
    nconf = 0
    for name, C in configs():
        nconf += 1
        bestcut = None
        _, qy, qx = C.shape
        for y0 in range(qy):
            best = None
            for L in range(0, LMAX + 1):
                Q = qx * QBASE // gcd(qx, QBASE)
                if cap(C, y0, L, Q):
                    best = (L, Q)
                if best:
                    break
            n += 1
            hist[best[0] if best else None] += 1
            if best and (bestcut is None or best[0] < bestcut):
                bestcut = best[0]
        per[bestcut] += 1
        if bestcut is None:
            worst.append((name, qy, qx))
    print(f"{n} cuts (MAXN = {MAXN}, LMAX = {LMAX}); least cap height L: "
          f"{dict(sorted(hist.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))} ({time.time() - t0:.0f}s)", flush=True)
    print(f"{nconf} configurations; least cap height over their cut rows: "
          f"{dict(sorted(per.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))}", flush=True)
    print("configurations with no cappable cut (name, vertical period, x-period):")
    for w in worst[:40]:
        print("  ", w)


if __name__ == '__main__':
    main()
