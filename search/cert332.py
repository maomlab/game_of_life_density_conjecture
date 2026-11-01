"""Exact rational certificate for the 3x3x2 space-time window (value 16/31?), with an
independent exhaustive verification over all 2^18 patterns."""
import sys, itertools, time, pickle
from fractions import Fraction as F
import numpy as np
import highspy
from lp3dfull import build

def life_rule(alive, k):
    return (k == 2 or k == 3) if alive else (k == 3)

def solve_vertex(a, b, T, partial, bound=30.0):
    pats, val, dirs, offs, nv, M, origin = build(a, b, T, partial)
    N = len(pats)
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "on")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -bound); hi = np.full(nv, bound); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    Mc = M.tocsc()
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = Mc.indptr.astype(np.int32); lp.a_matrix_.index_ = Mc.indices.astype(np.int32)
    lp.a_matrix_.value_ = Mc.data
    h.passModel(lp); h.run()
    x = np.array(h.getSolution().col_value)
    return x, pats, val, dirs, offs, M, origin

if __name__ == "__main__":
    a, b, T = 3, 3, 2
    partial = '--partial' in sys.argv
    t0 = time.time()
    x, pats, val, dirs, offs, M, origin = solve_vertex(a, b, T, partial)
    print("LP c =", x[0], f"({time.time()-t0:.1f}s)")
    c_target = F(x[0]).limit_denominator(1000)
    print("target", c_target)
    best = None
    for D in [c_target.denominator * k for k in (1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 30, 40, 60, 120)]:
        xi = np.round(x * D).astype(np.int64)
        lhs = M[:, 1:] @ xi[1:] + (val * D).astype(np.int64)
        mx = int(lhs.max())
        print("D", D, "max lhs/D =", F(mx, D), float(F(mx, D)))
        if F(mx, D) <= c_target:
            best = (D, xi, mx); break
    if best is None:
        sys.exit("rationalisation failed")
    D, xi, mx = best
    # independent exhaustive verification over all 2^18 patterns
    A = a * b
    pos = lambda i, j, s: s * A + j * a + i
    tabs = []
    for k, d in enumerate(dirs):
        Wi, keys, _, _, (di, dj, ds) = d
        tab = {int(kk): int(xi[offs[k] + n]) for n, kk in enumerate(keys)}
        tabs.append((Wi, (di, dj, ds), tab))
    worst = None; cnt = 0
    for P in range(1 << (A * T)):
        bit = lambda i, j, s: (P >> pos(i, j, s)) & 1
        ok = True
        for s in range(T - 1):
            for j in range(1, b - 1):
                for i in range(1, a - 1):
                    k = sum(bit(i + di, j + dj, s) for di in (-1, 0, 1) for dj in (-1, 0, 1)) - bit(i, j, s)
                    if int(life_rule(bit(i, j, s), k)) != bit(i, j, s + 1):
                        ok = False
        if not ok:
            continue
        cnt += 1
        tot = D * bit(*origin)
        for Wi, (di, dj, ds), tab in tabs:
            k1 = sum(bit(i + di, j + dj, s + ds) << n for n, (i, j, s) in enumerate(Wi))
            k0 = sum(bit(i, j, s) << n for n, (i, j, s) in enumerate(Wi))
            tot += tab.get(k1, None) - tab.get(k0, None)
        if worst is None or tot > worst:
            worst = tot
    print("independent check:", cnt, "admissible patterns, max", F(worst, D), "<= c:", F(worst, D) <= c_target)
    pickle.dump(dict(D=D, C=int(c_target * D), tabs=tabs, origin=origin, a=a, b=b, T=T, partial=partial),
                open(f"cert332{'p' if partial else ''}.pkl", "wb"))
