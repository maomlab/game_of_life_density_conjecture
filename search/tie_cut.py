"""Is there a tie theta(centre, live neighbours) of ONE generation with
    mean of  x + F(x) - 1 + theta(x) - theta(F(x))  <= 0   for every configuration x?          (2026-12-29, ROADMAP H.6)
It would prove the conjecture.  Cutting planes over the 18 numbers: an LP over all patterns known so far, against (1) every configuration on small tori, also with a shift (csrc/tie_small.c), and
(2) annealing on a card on larger ones (csrc/tie_anneal.cu), always with the present tie.  It ends when a mixture of real patterns refutes the family (v > 0) or QUIET rounds of annealing find nothing.

usage: tie_cut.py DIR ROUNDS [LIB.npz ...]       DIR/rows.npz: the patterns (goes on from there), DIR/theta18, DIR/log       env TIE_SMALL (the program), GPU_LOCK, BIG (tori), SWEEPS, QUIET, LARGEST (30)"""
import fcntl
import json
import os
import subprocess
import sys
import time

import numpy as np
from scipy.optimize import linprog

D, E, t0 = sys.argv[1], os.environ, time.time()
os.makedirs(D, exist_ok=True)
log = open(f'{D}/log', 'a')


def say(m):
    print(f'{time.strftime("%H:%M:%S")} {m} ({time.time() - t0:.0f}s)', file=log, flush=True)


def nb(Z):
    return sum(np.roll(Z, (i, j), (1, 2)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - Z


def life(Z):
    n = nb(Z)
    return ((n == 3) | ((Z == 1) & (n == 2))).astype(np.int8)


rows, seen, src = [], set(), []


def add(c, h, N, s):
    k = np.array((c, *h, N), dtype=np.int64)
    if not k[:-1].any():
        return 0
    k = tuple(k // np.gcd.reduce(np.abs(k)))
    if k in seen:
        return 0
    seen.add(k)
    rows.append(k)
    src.append(s)
    return 1


def add_patterns(Z, orbit=1):
    m = 0
    for _ in range(orbit):
        Y = life(Z)
        H = [np.stack([np.bincount((9 * a + n).ravel(), minlength=18) for a, n in zip(A, nb(A))]) for A in (Z, Y)]
        c = Z.sum((1, 2)).astype(int) + Y.sum((1, 2)).astype(int) - Z[0].size
        for i in range(len(Z)):
            m += add(int(c[i]), H[0][i] - H[1][i], Z[0].size, f'{Z.shape[1]} {Z.shape[2]} 0 ' + ''.join(map(str, Z[i].ravel())))
        Z = Y
    return m


def lp():
    A = np.array(rows, dtype=float)
    A = A[:, :-1] / A[:, -1:]
    c, M = A[:, 0], A[:, 1:]
    r = linprog(np.r_[1, np.zeros(18)], A_ub=np.c_[-np.ones(len(c)), M], b_ub=-c, bounds=[(0, None)] + [(-2, 2)] * 18, method='highs')
    assert r.status == 0, r.message
    v, w = r.x[0], -r.ineqlin.marginals
    if v > 1e-7:
        return v, r.x[1:], w, 0.0
    # a point in the middle: the rows that can be slack get as much slack as possible (at most 0.02 of their length each)
    s = np.linalg.norm(M, axis=1)
    k = len(c)
    q = linprog(np.r_[np.zeros(18), -np.ones(k)], A_ub=np.c_[M, np.diag(s)] if k < 1500 else __import__('scipy.sparse', fromlist=['x']).hstack([M, __import__('scipy.sparse', fromlist=['x']).diags(s)]).tocsr(),
                b_ub=-c + 1e-9, bounds=[(-2, 2)] * 18 + [(0, 0.02)] * k, method='highs')
    if q.status:
        return v, r.x[1:], w, -1.0
    return v, q.x[:18], w, float((q.x[18:] < 1e-7).sum())


def small(sizes, th):
    n, best = 0, 0.0
    for R, C, s in sizes:
        o = subprocess.run([E['TIE_SMALL'], f'{D}/theta18', str(R), str(C), '300', f'{D}/small.txt', str(s)], capture_output=True, text=True, check=True).stdout
        m = 0
        for line in open(f'{D}/small.txt'):
            a = list(map(int, line.split()))
            m += add(a[1], np.array(a[2:]), R * C, f'{R} {C} {s} ' + ''.join(str(a[0] >> i & 1) for i in range(R * C)))
        n += m
        best = max(best, float(o.split('mean ')[1].split(')')[0]))
        if n > 400:
            break
    return n, best


def anneal(R, C, seed):
    f = f'{D}/found.bin'
    if os.path.exists(f):
        os.remove(f)
    with open(E['GPU_LOCK'], 'a') as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        o = subprocess.run(['bin/tie_anneal_gpu', f'{D}/theta', str(R), str(C), E.get('SWEEPS', '3000'), '0.4', '0.03', '8192', '1', str(seed), f, '2', '2e-3'], capture_output=True, text=True, check=True).stdout.strip()
    m = 0
    if os.path.exists(f):
        a = np.fromfile(f, dtype=np.uint64).reshape(-1, R)[:400]
        m = add_patterns(((a[:, :, None] >> np.arange(C, dtype=np.uint64)) & np.uint64(1)).astype(np.int8), 6)
    say(f'  {o}; {m} new')
    return m


def main():
    if os.path.exists(f'{D}/rows.npz'):
        Z = np.load(f'{D}/rows.npz')
        for k, s in zip(Z['rows'], Z['src']):
            add(int(k[0]), k[1:-1], int(k[-1]), str(s))
    for f in sys.argv[3:]:
        L = np.load(f)
        for g in L.files:
            R, C = map(int, g.split('_'))
            add_patterns(np.unpackbits(L[g], axis=1, count=R * C).reshape(-1, R, C).astype(np.int8))
    say(f'{len(rows)} different rows to begin with')
    top = int(E.get('LARGEST', '30'))
    sizes = sorted((R * C, R, C, s) for R in range(3, 11) for C in range(3, 11) for s in range(C // 2 + 1) if R * C <= top and (s or R <= C))
    stages = [[q[1:] for q in sizes if a <= q[0] <= b] for a, b in ((9, 21), (22, 25), (26, 28), (29, 30))]
    big = [tuple(map(int, a.split('x'))) for a in E.get('BIG', '10x10,12x12,9x9,14x14,9x12,11x11,16x16,10x14,9x10,20x20,12x16,13x13,9x14,10x12,24x24,15x15,9x16,11x12,18x18,10x16').split(',')]
    w9 = np.arange(1 << 18) & 511
    f18 = (w9 >> 4 & 1) * 9 + np.array([bin(i & ~16).count('1') for i in range(512)])[w9]
    turn = quiet = 0
    for k in range(int(sys.argv[2])):
        v, th, w, tight = lp()
        say(f'round {k}: {len(rows)} rows, v = {v:.7f}; {int(tight)} rows cannot be slack (or were not made so)' if v <= 1e-7 else f'round {k}: {len(rows)} rows, v = {v:.7f} on {int((w > 1e-9).sum())} rows')
        th.tofile(f'{D}/theta18')
        th[f18].tofile(f'{D}/theta')
        np.savez_compressed(f'{D}/rows.tmp.npz', rows=np.array(rows), src=np.array(src))
        os.replace(f'{D}/rows.tmp.npz', f'{D}/rows.npz')
        if v > 1e-7:
            on = np.flatnonzero(w > 1e-9)
            json.dump(dict(v=v, w=[float(x) for x in w[on]], rows=[list(map(int, rows[i])) for i in on], src=[src[i] for i in on]), open(f'{D}/refuted.json', 'w'), indent=1)
            say('REFUTED (floating point): ' + ', '.join(src[i][:9] for i in on))
            return
        for q, st in enumerate(stages):
            n, best = small(st, th)
            if n:
                say(f'  tori of stage {q}: largest mean {best:.6f}, {n} new')
                break
        else:
            say('  no configuration on any of the small tori beats this tie')
            while quiet < int(E.get('QUIET', '40')):
                n = anneal(*big[turn % len(big)], seed=1000 + turn)
                turn, quiet = turn + 1, 0 if n else quiet + 1
                if n:
                    break
            else:
                return say('SURVIVES: theta(dead, 0..8), theta(live, 0..8) = ' + ' '.join(f'{x:.5f}' for x in th))


if __name__ == '__main__':
    main()
