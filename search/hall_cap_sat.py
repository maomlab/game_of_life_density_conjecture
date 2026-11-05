"""Can a band of two full stator rows (rows 1, 3) with a dead row between (row 2) sit on a W x H torus
with fewer than W always-dead cells in rows 0 and 4?  SAT would mean U = rows 1 and 3 violates H1
(hall_violator_sat.py).  BOUND=b replaces W - 1 (to find the least number of dead cells the caps need).
Results (2026-11-05): UNSAT on every W x H in {6, 9, 12} x {8, 10, 12}; the caps need >= W dead cells in
total (a cap X D Y D of period 4 has dead density 1/2), so a capped band is tight, not violating.
usage (from search/): [BOUND=b] python3 hall_cap_sat.py WxH ..."""
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def life(c, n): return int(n == 3 or (c and n == 2))
def run(W, H):
    pool = IDPool()
    x = lambda i, j, t: pool.id(('x', i % H, j % W, t))
    cl = []
    for i in range(H):
        for j in range(W):
            nb = [(i + a, j + b) for a in (-1, 0, 1) for b in (-1, 0, 1) if a or b]
            for t in (0, 1):
                for mask in range(512):
                    c, n = mask & 1, bin(mask >> 1).count('1')
                    for nxt in (0, 1):
                        if life(c, n) != nxt:
                            cl.append([(-1 if c else 1) * x(i, j, t)] + [(-1 if (mask >> (k + 1)) & 1 else 1) * x(a, b, t)
                                      for k, (a, b) in enumerate(nb)] + [(-1 if nxt else 1) * x(i, j, 1 - t)])
    for j in range(W):
        for t in (0, 1):
            cl += [[x(1, j, t)], [x(3, j, t)], [-x(2, j, t)]]
    dl = []
    for i in (0, 4):
        for j in range(W):
            d = pool.id(('d', i, j))            # d >= dead in both phases
            cl.append([d, x(i, j, 0), x(i, j, 1)])
            dl.append(d)
    cl += CardEnc.atmost(lits=dl, bound=int(__import__('os').environ.get('BOUND', W - 1)), vpool=pool, encoding=EncType.seqcounter).clauses
    s = Cadical153(bootstrap_with=cl)
    t0 = time.time(); r = s.solve()
    if r:
        m = set(l for l in s.get_model() if l > 0)
        g = [''.join('S' if x(i, j, 0) in m and x(i, j, 1) in m else 'D' if x(i, j, 0) not in m and x(i, j, 1) not in m
                     else 'X' if x(i, j, 0) in m else 'Y' for j in range(W)) for i in range(H)]
        return True, time.time() - t0, g
    return False, time.time() - t0, None
for W, H in [(int(a), int(b)) for a, b in (t.split('x') for t in sys.argv[1:])]:
    r, dt, g = run(W, H)
    b = int(__import__('os').environ.get('BOUND', W - 1))
    if b < W:
        msg = 'VIOLATION: H1 FAILS' if r else 'no violating cap'
    else:
        msg = f'caps with <= {b} dead cells exist (not a violation)' if r else f'caps need > {b} dead cells'
    print(f"W={W} H={H}: {msg} ({dt:.1f}s)", flush=True)
    if r:
        for row in g: print('   ', row)
