"""SAT: is there a period-p orbit (life^p x = x) on the twisted torus Z^2/<(a,0),(s,b)> whose
total live count over the p phases exceeds p*N/2 ?  usage: pk_sat.py a b s p timeout"""
import sys, itertools, time, threading
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def life(alive, k):
    return k == 3 or (alive and k == 2)

# prime-implicant style clause set for one cell: enumerate 512 assignments (simple and safe)
def run(a, b, s, p, tl):
    pool = IDPool()
    def X(t, i, j):
        t %= p
        q, r = divmod(j, b)
        i = (i - q * s) % a
        return pool.id((t, i, r))
    cls = []
    for t in range(p):
        for j in range(b):
            for i in range(a):
                ins = [X(t, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1)]
                out = X(t + 1, i, j)
                for bits in itertools.product((0, 1), repeat=9):
                    # duplicated variables (tiny tori): skip inconsistent assignments
                    asg = {}
                    okk = True
                    for v, bb in zip(ins, bits):
                        if asg.setdefault(v, bb) != bb: okk = False; break
                    if not okk: continue
                    k = sum(bits) - bits[4]
                    o = life(bits[4], k)
                    cl = sorted(set((-v if bb else v) for v, bb in zip(ins, bits)))
                    if out in asg:
                        if asg[out] == int(o): continue
                        cls.append(cl)
                    else:
                        cls.append(cl + [out if o else -out])
    xs = [pool.id((t, i, j)) for t in range(p) for i in range(a) for j in range(b)]
    N = a * b
    K = p * N // 2 + 1
    card = CardEnc.atleast(lits=xs, bound=K, vpool=pool, encoding=EncType.kmtotalizer)
    t0 = time.time()
    with Cadical153(bootstrap_with=cls + card.clauses) as S:
        timer = threading.Timer(tl, S.interrupt); timer.start()
        res = S.solve_limited(expect_interrupt=True)
        timer.cancel()
        dt = time.time() - t0
        if res is None: return 'timeout', dt, None
        if res:
            m = set(l for l in S.get_model() if l > 0)
            return 'SAT', dt, [[[int(pool.id((t, i, j)) in m) for i in range(a)] for j in range(b)] for t in range(p)]
        return 'UNSAT', dt, None

if __name__ == "__main__":
    a, b, s, p = map(int, sys.argv[1:5]); tl = float(sys.argv[5])
    res, dt, g = run(a, b, s, p, tl)
    print(f"torus a={a} b={b} s={s} p={p}: {res} ({dt:.0f}s)", flush=True)
    if g:
        for t, gr in enumerate(g):
            print(f"t={t}"); [print(''.join('#' if c else '.' for c in row)) for row in gr]
