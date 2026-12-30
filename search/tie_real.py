"""Can the marked programme reach 0 at all?  Real patterns against every tie on 3 x 3 blocks (2026-12-29, ROADMAP A.5).

With unlimited memory the programme bounds, for a function Theta of the windows (x, F(x)) (one value per class of the eight symmetries), the mean of
    e = x + F(x) - 1 + Theta(x, F(x)) - Theta(F(x), F(F(x)))
over ALL configurations x (docs/marked_strips.md).  For a pattern p on a torus that is c_p + <d_p, Theta>, with d_p the difference of two window statistics.  So
    v = min over Theta of the largest c_p + <d_p, Theta>, p in a library of real patterns
is a lower bound for every table of every size with this tie.  v > 0 comes with weights w_p >= 0 of sum 1, sum w_p d_p = 0, sum w_p c_p = v: a mixture of real patterns that proves it.
Loop: search patterns that beat the current Theta (csrc/tie_anneal.cu), add them with their whole orbits, solve the LP (among its solutions one near the start), again.

usage: tie_real.py DIR THETA ROUNDS        DIR/lib.npz the library (goes on from there), DIR/theta the tie, DIR/log
env TORI ('9 10,10 10,...': some of them, in turn, every round), PER (4 tori a round), SWEEPS, T0, T1, REPLICAS, START, GPU_LOCK, BOX (1.0: |Theta - start| at most that much), UNTIL (stop when v is above it)
TIE: the ties that are allowed (ROADMAP G.8: how simple can one be?): '' every function of the window up to its symmetries; 'counts' the two centre cells and the live neighbours of each;
'sums' the live cells of the two blocks; 'x' the centre and the live neighbours of x only; 'edge' the centre, the edge and the corner neighbours of x; 'block' the whole 3 x 3 block of x; 'cells' the two centres only.  START file 'zero': Theta = 0.  A value v > 0 refutes the whole family."""
import fcntl
import os
import subprocess
import sys
import time

import numpy as np
import scipy.sparse as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'src'), os.path.join(ROOT, 'search')]
E, W = os.environ, 1 << 18


def life(X):
    n = sum(np.roll(X, (i, j), (1, 2)) for i in (-1, 0, 1) for j in (-1, 0, 1)) - X
    return ((n == 3) | ((X == 1) & (n == 2))).astype(np.int8)


def codes(X):
    return sum(np.roll(X, (1 - r, 1 - c), (1, 2)).astype(np.int64) << (3 * r + c) for r in range(3) for c in range(3))


def classes():
    w, tie = np.arange(W), E.get('TIE', '')
    if tie:
        pop = np.array([bin(v).count('1') for v in range(512)])
        a, b = w & 511, w >> 9
        if tie == 'block':                                    # any function of the 3 x 3 block of ONE generation, up to the eight symmetries: 102 classes
            import marked_lp as ML
            f = np.minimum.reduce([t[a] for t in ML.MOVES])
            return np.unique(f, return_index=True)[1][np.unique(f, return_inverse=True)[1]]
        if tie == 'sym':                                      # Theta(x, y) = Theta(y, x): the tie is 0 on every period-2 pattern, in whole numbers too
            import marked_lp as ML
            return np.minimum(ML.pair_class(a, b), ML.pair_class(b, a))
        if tie == 'edge':                                     # the centre, the live edge neighbours and the live corner neighbours of x: 50 classes
            f = (a >> 4 & 1) + 2 * pop[a & 0b010101010 & ~16] + 10 * pop[a & 0b101000101]
            return np.unique(f, return_index=True)[1][np.unique(f, return_inverse=True)[1]]
        ca, cb, na, nb = a >> 4 & 1, b >> 4 & 1, pop[a & ~16], pop[b & ~16]
        f = {'counts': ca + 2 * cb + 4 * (na + 9 * nb), 'sums': pop[a] + 10 * pop[b], 'x': ca + 2 * na, 'cells': ca + 2 * cb}[tie]
        return np.unique(f, return_index=True)[1][np.unique(f, return_inverse=True)[1]]      # a class is named by its first window, as below
    import marked_lp as ML
    return ML.pair_class(w & 511, w >> 9)


def orbits(X, most=60):
    """every pattern with its next generations until one was seen before (at most `most`): distinct ones"""
    seen, out = set(), []
    for _ in range(most):
        new = [i for i, x in enumerate(X) if (k := x.tobytes()) not in seen and not seen.add(k)]
        X = X[new]
        if not len(X):
            break
        out.append(X)
        X = life(X)
    return np.concatenate(out) if out else X


def rows(X, cls):
    """c (sum of x + F(x) - 1 over the torus, an integer) and d (counts by class) of patterns on one torus"""
    Y = life(X)
    a, b, c = codes(X), codes(Y), codes(life(Y))
    n, N = len(X), X[0].size
    p, q = cls[(a | b << 9).reshape(n, -1)], cls[(b | c << 9).reshape(n, -1)]
    i = np.repeat(np.arange(n), N)
    d = sp.coo_matrix((np.concatenate([np.ones(n * N), -np.ones(n * N)]), (np.concatenate([i, i]), np.concatenate([p.ravel(), q.ravel()]))), shape=(n, W)).tocsr()
    d.eliminate_zeros()
    return (X.sum((1, 2), dtype=np.int64) + Y.sum((1, 2), dtype=np.int64) - N), d


def solve(c, D, start, box, room=0.0):
    """v and Theta (by class): the least largest value, then the Theta nearest to `start` (sum of distances) that gives v + 1e-7; the weights of the patterns.
    room: patterns that can be below v by that much are"""
    from scipy.optimize import linprog
    use = np.unique(D.indices)
    A, m = D[:, use].tocsr(), len(use)
    base = c + A @ start[use]
    r = linprog(np.concatenate([[1.0], np.zeros(m)]), A_ub=sp.hstack([-np.ones((len(c), 1)), A]).tocsr(), b_ub=-base, bounds=[(0, None)] + [(-box, box)] * m, method='highs')      # v >= 0: stripes (a still life of density 1/2) have the mean 0 for every Theta
    assert r.status == 0, r.message
    v, w = float(r.x[0]), -r.ineqlin.marginals
    if room:                                                 # as much slack as there is, up to `room` a pattern
        n = len(c)
        s = linprog(np.concatenate([np.zeros(m), -np.ones(n)]), A_ub=sp.hstack([A, sp.eye(n)]).tocsr(), b_ub=v + 1e-9 - base, bounds=[(-box, box)] * m + [(0, room)] * n, method='highs')
        if s.status == 0:
            base = base + np.maximum(s.x[m:] - 1e-7, 0)
    q = linprog(np.concatenate([np.zeros(m), np.ones(m)]), A_ub=sp.vstack([sp.hstack([A, sp.csr_matrix((len(c), m))]), sp.hstack([sp.eye(m), -sp.eye(m)]), sp.hstack([-sp.eye(m), -sp.eye(m)])]).tocsr(),
                b_ub=np.concatenate([v + 1e-7 - base, np.zeros(2 * m)]), bounds=[(-box, box)] * m + [(0, None)] * m, method='highs')
    t = start.copy()
    t[use] += q.x[:m] if q.status == 0 else r.x[1:]
    return v, t, w, float(np.abs(t - start).max())


def main():
    D, start, rounds = sys.argv[1], np.zeros(W) if sys.argv[2] == 'zero' else np.fromfile(sys.argv[2]), int(sys.argv[3])
    os.makedirs(D, exist_ok=True)
    cls, t0, log = classes(), time.time(), open(f'{D}/log', 'a')

    def say(m):
        print(f'{m} ({time.time() - t0:.0f}s)', file=log, flush=True)
    tori = [tuple(int(v) for v in t.split()) for t in E.get('TORI', '9 10,10 10,9 12,10 12,10 14,12 12,11 12,12 14,14 14').split(',')]
    lib = {}                                                 # torus -> patterns
    if os.path.exists(f'{D}/lib.npz'):
        Z = np.load(f'{D}/lib.npz')
        lib = {tuple(int(v) for v in f.split('_')): np.unpackbits(Z[f], axis=1, count=int(np.prod([int(v) for v in f.split('_')]))).reshape(-1, *[int(v) for v in f.split('_')]).astype(np.int8) for f in Z.files}
    theta = np.fromfile(f'{D}/theta') if os.path.exists(f'{D}/theta') else start.copy()
    theta.tofile(f'{D}/theta')
    v = float(E.get('V0', '0'))
    for k in range(rounds):
        if os.path.exists(f'{D}/stop'):
            break
        for j in range(int(E.get('PER', '4'))):
            R, C = tori[(k * int(E.get('PER', '4')) + j) % len(tori)]
            out = f'{D}/found.bin'
            if os.path.exists(out):
                os.remove(out)
            with open(E.get('GPU_LOCK', f'{D}/lock'), 'a') as lk:
                fcntl.flock(lk, fcntl.LOCK_EX)
                q = subprocess.run([f'{ROOT}/bin/tie_anneal_gpu', f'{D}/theta', str(R), str(C), E.get('SWEEPS', '1500'), E.get('T0', '0.4'), E.get('T1', '0.03'), E.get('REPLICAS', '10240'), '1', str(int(time.time())), out, E.get('START', '0'),
                                    str(max(v, 0) * R * C + 2e-3)], stdout=subprocess.PIPE, text=True, check=True)
            n = 0
            if os.path.exists(out):
                a = np.fromfile(out, dtype=np.uint64).reshape(-1, R)
                a = a[np.random.default_rng(k).permutation(len(a))[:int(E.get('KEEP', '600'))]]
                X = orbits(((a[:, :, None] >> np.arange(C, dtype=np.uint64)) & np.uint64(1)).astype(np.int8), 12)
                have = {x.tobytes() for x in lib.get((R, C), ())}
                new = [x for x in X if x.tobytes() not in have]
                n = len(new)
                if n:
                    lib[(R, C)] = np.concatenate([lib[(R, C)], np.stack(new)]) if (R, C) in lib else np.stack(new)
            say(f'  {q.stdout.strip()}; {n} new patterns')
        if not lib:
            continue
        got = [(rows(X, cls), R * C) for (R, C), X in lib.items()]
        c = np.concatenate([g[0][0] / g[1] for g in got])
        M = sp.vstack([g[0][1] / g[1] for g in got]).tocsr()
        v, t, w, far = solve(c, M, start, float(E.get('BOX', '1.0')))
        t = t[cls]                                           # one value per class
        t.tofile(f'{D}/theta')
        np.savez_compressed(f'{D}/lib.tmp.npz', **{f'{R}_{C}': np.packbits(X.reshape(len(X), -1).astype(np.uint8), axis=1) for (R, C), X in lib.items()})
        os.replace(f'{D}/lib.tmp.npz', f'{D}/lib.npz')
        np.savez(f'{D}/dual.npz', w=w, c=c, v=v)
        say(f'round {k}: {len(c)} patterns, {len(np.unique(M.indices))} classes; least largest mean v = {v:.7f} (weights: sum {w.sum():.4f} on {int((w > 1e-9).sum())}; |sum w d| {np.abs(M.T @ w).sum():.1e}); Theta moved by at most {far:.4f}')
        if v > float(E.get('UNTIL', 'inf')) and np.abs(M.T @ w).sum() < 1e-9:      # the family is refuted: search/tie_refute.py makes it exact
            break


if __name__ == '__main__':
    main()
