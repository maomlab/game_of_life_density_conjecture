"""Are the heaviest glue patterns really glue?  For each pattern saved by p2_glue_gpu.py (a 3 x l
pair-window pattern that occurs in no known density-1/2 orbit), ask a SAT solver whether some orbit
of time period dividing 2 on a twisted torus Z^2/<(a,0),(s,b)> with at most NMAX cells has average
density exactly 1/2 and contains the pattern.  A hit means the pattern is a genuine extremal piece
that the enumeration (tori with at most 32 cells, cylinders of vertical period <= 6) missed.
usage: [NMIN=1] [NMAX=48] [TL=20] [TOPN=60] python3 p2_extend_sat.py COLS ROWS      (run from search/)"""
import itertools
import os
import sys
import time
import threading
from multiprocessing import Pool
import numpy as np
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

k, l = int(sys.argv[1]), int(sys.argv[2])
NMAX = int(os.environ.get('NMAX', '48'))
NMIN = int(os.environ.get('NMIN', '1'))
TL = float(os.environ.get('TL', '20'))
TOPN = int(os.environ.get('TOPN', '60'))


def lattices():
    out = []
    for a in range(1, NMAX + 1):
        for b in range(1, NMAX // a + 1):
            if a * b >= max(2 * k * l // 3, NMIN):   # small tori cannot hold most patterns
                for s in range(a):
                    out.append((a, b, s))
    out.sort(key=lambda t: (t[0] * t[1], t))
    return out


def solve(pat, a, b, s):
    pool = IDPool()

    def X(t, i, j):
        t %= 2
        q, r = divmod(j, b)
        return pool.id((t, (i - q * s) % a, r))
    cls = []
    for t in range(2):
        for j in range(b):
            for i in range(a):
                ins = [X(t, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1)]
                out = X(t + 1, i, j)
                for bits in itertools.product((0, 1), repeat=9):
                    asg, ok = {}, True
                    for v, bb in zip(ins, bits):
                        if asg.setdefault(v, bb) != bb:
                            ok = False
                            break
                    if not ok:
                        continue
                    kk = sum(bits) - bits[4]
                    o = kk == 3 or (bits[4] and kk == 2)
                    cl = sorted(set((-v if bb else v) for v, bb in zip(ins, bits)))
                    if out in asg:
                        if asg[out] != int(o):
                            cls.append(cl)
                    else:
                        cls.append(cl + [out if o else -out])
    # the pattern, window cell (i, j) of phase t at torus cell (i, j)
    for t in range(2):
        for j in range(l):
            for i in range(k):
                bit = (pat >> (t * k * l + j * k + i)) & 1
                v = X(t, i, j)
                cls.append([v] if bit else [-v])
    xs = [pool.id((t, i, j)) for t in range(2) for i in range(a) for j in range(b)]
    card = CardEnc.equals(lits=xs, bound=a * b, vpool=pool, encoding=EncType.kmtotalizer)
    with Cadical153(bootstrap_with=cls + card.clauses) as S:
        timer = threading.Timer(TL, S.interrupt)
        timer.start()
        res = S.solve_limited(expect_interrupt=True)
        timer.cancel()
    return res


def work(arg):
    n, pat = arg
    t0 = time.time()
    timeouts = 0
    for (a, b, s) in lattices():
        r = solve(int(pat), a, b, s)
        if r:
            return n, f"SAT on <({a},0),({s},{b})> (N={a * b})", time.time() - t0
        if r is None:
            timeouts += 1
    return n, f"none up to N={NMAX} ({timeouts} timeouts)", time.time() - t0


if __name__ == '__main__':
    top = np.load(f'logs/p2_glue_{k}{l}_top.npy')[:TOPN]
    tot = top[:, 1].sum() / 1e12
    with Pool(int(os.environ.get('JOBS', '8'))) as P:
        res = sorted(P.map(work, list(enumerate(top[:, 0]))))
    hit = 0.0
    for n, msg, dt in res:
        m = top[n, 1] / 1e12
        if msg.startswith('SAT'):
            hit += m
        print(f"pattern {n}: mass {m:.5f}, density {top[n, 2] / 2:.2f}: {msg} ({dt:.0f}s)", flush=True)
    print(f"RESULT {k}x{l} (N in [{NMIN}, {NMAX}]): {sum(m.startswith('SAT') for _, m, _ in res)} of {len(res)} glue patterns "
          f"extend to density-1/2 orbits (mass {hit:.4f} of {tot:.4f})", flush=True)
