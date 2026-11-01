"""Search for space-time periodic Life orbits on an m x n torus with period p and spatial shift
(sx, sy): life^p(x) = x shifted by (sx, sy).  Maximise the total number of live cells over the
p phases (i.e. the space-time density).  Evidence for caveat (a): an orbit with density > 1/2
(even a moving one) would rule out any certificate with c = 1/2."""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def life_rule(alive, k):
    return (k == 2 or k == 3) if alive else (k == 3)

def max_density(m, n, p, sx, sy, time_limit=60):
    pool = IDPool()
    X = lambda t, i, j: pool.id(('x', t % p, i % m, j % n)) if t < p else pool.id(('x', 0, (i - sx) % m, (j - sy) % n))
    clauses = []
    for t in range(p):
        for i in range(m):
            for j in range(n):
                ins = [X(t, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1)]  # center at index 4
                out = X(t + 1, i, j)
                for bits in itertools.product((0, 1), repeat=9):
                    k = sum(bits) - bits[4]
                    o = life_rule(bits[4], k)
                    cl = [(-v if b else v) for v, b in zip(ins, bits)]
                    clauses.append(cl + [out if o else -out])
    allx = [pool.id(('x', t, i, j)) for t in range(p) for i in range(m) for j in range(n)]
    N = len(allx)
    best = None
    lo = N // 2 + 1  # strictly more than half
    K = lo
    while K <= N:
        card = CardEnc.atleast(lits=allx, bound=K, vpool=pool, encoding=EncType.seqcounter)
        with Cadical153(bootstrap_with=clauses + card.clauses) as s:
            import threading
            timer = threading.Timer(time_limit, s.interrupt); timer.start()
            res = s.solve_limited(expect_interrupt=True)
            timer.cancel()
            if res is None:
                return 'timeout', N
            if res:
                model = set(l for l in s.get_model() if l > 0)
                cnt = sum(1 for v in allx if v in model)
                best = cnt
                K = cnt + 1
            else:
                break
    return best, N

if __name__ == "__main__":
    t0 = time.time()
    found = []
    sizes = [tuple(map(int, a.split('x'))) for a in sys.argv[1].split(',')] if len(sys.argv) > 1 else [(4, 4)]
    periods = list(map(int, sys.argv[2].split(','))) if len(sys.argv) > 2 else [1, 2, 3, 4]
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    timeouts = []
    for (m, n) in sizes:
        for p in periods:
            shifts = {(0, 0)} | {(sx, sy) for sx in range(0, min(p, m // 2) + 1) for sy in range(0, min(p, n // 2) + 1)}
            for (sx, sy) in sorted(shifts):
                if abs(sx) + abs(sy) > p:   # speed of light
                    continue
                best, N = max_density(m, n, p, sx, sy, tl)
                if best == 'timeout':
                    timeouts.append((m, n, p, sx, sy)); print(f"timeout {m}x{n} p={p} shift=({sx},{sy})", flush=True)
                    continue
                if best is not None:
                    print(f"FOUND density > 1/2: torus {m}x{n} p={p} shift=({sx},{sy}): {best}/{N}", flush=True)
                    found.append((m, n, p, sx, sy, best, N))
        print(f"done torus {m}x{n} ({time.time()-t0:.0f}s)", flush=True)
    print("total found:", len(found), "timeouts:", len(timeouts))
