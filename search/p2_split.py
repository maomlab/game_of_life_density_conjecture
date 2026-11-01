"""Stator / rotor splitting test for period-2 oscillators (paper, "Why period 2 is different").

For a period-2 oscillator with phases A, B = life(A), let S = A & B (stator), R = A ^ B (rotor).
If R splits into X1, X2 with max degree(S | X_i) <= 3 for i = 1, 2, Elkies' theorem gives average
density (|S u X1| + |S u X2|) / 2 <= 1/2.  This script tests:
  split   : does such a split exist (SAT, colourings with the period of the N x N supercell,
            retried on the doubled supercell)?
  half    : the largest X subset of R with max degree(S | X) <= 3 (integer program, HiGHS),
            compared with |R| / 2.
Input: lines 'P2 a b s x y' from torus/p2dump (all period-2 orbits on the torus <(a,0),(s,b)>),
or the representative density-1/2 cycles built in (--reps).
usage: python3 p2_split.py split|half FILE      python3 p2_split.py split|half --reps
Results (2026-10-31): of the nine types of density-1/2 period-2 cycles on tori with <= 32 cells,
five split and four do not (also not on doubled tori); for <(14,0),(4,2)> the largest X has
0.881 |R| / 2 cells."""
import sys, time
import numpy as np
import highspy
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
sys.path.insert(0, 'torus')
from bg_defects import torus_to_square, step

OFF = [(dy, dx) for dy in (-1, 0, 1) for dx in (-1, 0, 1) if (dy, dx) != (0, 0)]
# one density-1/2 period-2 cycle of each rotor fraction found on tori with <= 32 cells (HALF lines)
REPS = [(1, 4, 0, 3), (2, 4, 0, 30), (14, 2, 4, 148164182), (5, 4, 2, 444171), (16, 2, 7, 59699446),
        (12, 1, 5, 175), (5, 5, 2, 242877), (4, 5, 1, 63631), (4, 7, 1, 150008052)]


def canon(g, h):
    """Key of (g, h) up to translation and exchange of the phases."""
    best = None
    for G, H in ((g, h), (h, g)):
        for dy in range(G.shape[0]):
            for dx in range(G.shape[1]):
                k = np.roll(G, (dy, dx), (0, 1)).tobytes() + np.roll(H, (dy, dx), (0, 1)).tobytes()
                if best is None or k < best:
                    best = k
    return best


def neighbourhood(S, R, y, x):
    N = S.shape[0]
    base, rot = 0, []
    for dy, dx in OFF:
        yy, xx = (y + dy) % N, (x + dx) % N
        if S[yy, xx]:
            base += 1
        elif R[yy, xx]:
            rot.append((yy, xx))
    return base, rot


def splittable(g, h, cap=3):
    S, R = g & h, g ^ h
    N = g.shape[0]
    pool = IDPool()
    v = lambda c: pool.id(c)              # true: the rotor cell is in X1
    cl = []
    for y in range(N):
        for x in range(N):
            if not (S[y, x] or R[y, x]):
                continue
            base, rot = neighbourhood(S, R, y, x)
            for col in (1, 0):
                lits = [v(c) if col else -v(c) for c in rot]
                bound = cap - base
                if len(lits) <= bound:
                    continue
                if bound < 0:                 # cannot happen for a genuine oscillator
                    return False
                enc = CardEnc.atmost(lits=lits, bound=bound, vpool=pool, encoding=EncType.seqcounter)
                if S[y, x]:
                    cl.extend(enc.clauses)
                else:                         # constraint only if the cell itself is in that part
                    guard = -v((y, x)) if col else v((y, x))
                    cl.extend([c + [guard] for c in enc.clauses])
    with Cadical153(bootstrap_with=cl) as s:
        return s.solve()


def max_half(g, h, cap=3):
    S, R = g & h, g ^ h
    N = g.shape[0]
    rs = list(zip(*np.nonzero(R)))
    idx = {c: k for k, c in enumerate(rs)}
    if not rs:
        return 0, 0
    hs = highspy.Highs()
    hs.setOptionValue('output_flag', False)
    inf = highspy.kHighsInf
    for k in range(len(rs)):
        hs.addVar(0, 1)
        hs.changeColIntegrality(k, highspy.HighsVarType.kInteger)
    hs.changeColsCost(len(rs), np.arange(len(rs), dtype=np.int32), -np.ones(len(rs)))
    for y in range(N):
        for x in range(N):
            if not (S[y, x] or R[y, x]):
                continue
            base, rot = neighbourhood(S, R, y, x)
            if base + len(rot) <= cap:
                continue
            ii = [idx[c] for c in rot]
            if S[y, x]:
                hs.addRow(-inf, cap - base, len(ii), np.array(ii, dtype=np.int32), np.ones(len(ii)))
            else:
                ii.append(idx[(y, x)])
                vv = [1.0] * (len(ii) - 1) + [8.0]
                hs.addRow(-inf, cap - base + 8, len(ii), np.array(ii, dtype=np.int32), np.array(vv))
    hs.run()
    return int(round(-hs.getInfo().objective_function_value)), len(rs)


def cases(src):
    if src == '--reps':
        for (a, b, s, st) in REPS:
            g = torus_to_square(a, b, s, st)
            yield (a, b, s, st), g, step(g)
        return
    seen = set()
    for line in open(src):
        _, a, b, s, x, y = line.split()
        a, b, s, x, y = map(int, (a, b, s, x, y))
        g, h = torus_to_square(a, b, s, x), torus_to_square(a, b, s, y)
        k = canon(g, h)
        if k not in seen:
            seen.add(k)
            yield (a, b, s, x), g, h


if __name__ == '__main__':
    mode, src = sys.argv[1], sys.argv[2]
    t0 = time.time()
    for key, g, h in cases(src):
        assert (step(g) == h).all() and (step(h) == g).all()
        if mode == 'split':
            ok = splittable(g, h)
            ok2 = ok or splittable(np.tile(g, (2, 2)), np.tile(h, (2, 2)))
            print(key, 'splits' if ok else ('splits on doubled torus' if ok2 else 'does NOT split'),
                  f'({time.time() - t0:.0f}s)', flush=True)
        else:
            X, nR = max_half(g, h)
            print(key, f'|R|={nR} max|X|={X} ratio={X / (nR / 2) if nR else 1:.4f}',
                  f'({time.time() - t0:.0f}s)', flush=True)
