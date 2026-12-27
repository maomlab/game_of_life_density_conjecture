"""Three generations against two for oscillators of every period, on the smallest LPs: 3 x 3 windows without memory (2026-12-27).

Two generations: the law of the windows (x, F(x)) is invariant under shifts, and x and F(x) have the same law on 3 x 3 blocks.  Three generations: the law of the windows
(x, y, z) = (x, F(x), F(F(x))) is invariant under shifts, and (x, y) and (y, z) have the same law on 3 x 3 blocks.  Both hold for the average over the generations of an oscillator.
(Gluing (x, y) and (y, z) along y shows that the tie of the pairs alone adds nothing; what is new is that the law of the TRIPLES is invariant under shifts.)

The window sets: all 94 592 pair windows without the classes in results/three-generations/classes_removed.json (chosen so that period 2 just closes on 3 x 3 windows), and of these the N
with the least reduced cost in the LP with two generations, which keeps the value of that LP.
LINK: what neighbouring windows share of the third generation: full (default), flag (one bit: z = x on the whole shared 3 x 2 block or not),
row, outer (z on the centre row, on the outer rows), fewK (where z differs from x if at <= K cells, K < 6), none (a control: two generations again).
usage: [GPU=1 LIMIT=seconds LINK=...] strip_three_generations.py SET N        SET 1..4 or none; N = 0: all
"""
import json
import os
import sys

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src')]
import strip_soft_swap as Q   # noqa: E402


def code(B, step=1 << 20):
    return np.concatenate([Q.code(B[i:i + step].reshape(len(B[i:i + step]), -1)) for i in range(0, len(B), step)])


def triples(A):
    """all (x, y, z) with (x, y) and (y, z) in the set A of pair windows"""
    X, Y = code(A[:, 0]), code(A[:, 1])
    o = np.argsort(X, kind='stable')
    lo = np.searchsorted(X[o], Y)
    m = np.searchsorted(X[o], Y, 'right') - lo
    i = np.repeat(np.arange(len(A)), m)
    j = o[np.repeat(lo, m) + np.arange(len(i)) - np.repeat(np.cumsum(m) - m, m)]
    return np.concatenate([A[i], A[j][:, 1:]], axis=1)


def solve3(B):
    """(value, share of cells with F(F(x)) != x, text)"""
    n = len(B)
    least = None
    for f in (B, B[:, :, :, ::-1]):
        for s in range(4):
            c = code(np.rot90(f, s, axes=(2, 3)))
            least = c if least is None else np.minimum(least, c)
    _, of = np.unique(least, return_inverse=True)
    of = of.reshape(-1)
    P = sp.csr_matrix((1 / np.bincount(of)[of], (np.arange(n), of)), shape=(n, of.max() + 1))
    link = os.environ.get('LINK', 'full')
    if link == 'full':
        shared = code
    elif link == 'flag':                                         # of z only: is z = x on the whole shared block?
        shared = lambda C: 2 * code(C[:, :2]) + (C[:, 2] == C[:, 0]).all((1, 2))   # noqa: E731
    elif link in ('row', 'outer'):                               # z on the centre row (a function of y on a wide enough strip) or on the two outer rows
        shared = lambda C: code(C[:, :2]) * 16 + Q.code((C[:, 2, 1] if link == 'row' else C[:, 2, ::2].reshape(len(C), -1)))   # noqa: E731
    elif link.startswith('few'):                                 # fewK: where z differs from x, if at no more than K of the 6 cells; else only that there are more
        def shared(C):
            d = (C[:, 2] != C[:, 0]).reshape(len(C), -1)
            return code(C[:, :2]) * 64 + np.where(d.sum(1) <= int(link[3:]), Q.code(d), 63)
    elif link == 'none':
        shared = lambda C: code(C[:, :2])   # noqa: E731
    else:
        raise SystemExit(f'LINK={link}?')
    eq = []
    Q.eq_law(eq, n, shared(B[:, :, :, :-1]), shared(B[:, :, :, 1:]))
    Q.eq_law(eq, n, code(B[:, :2]), code(B[:, 1:]))
    E = (sp.vstack(eq) @ P).tocsr()
    c = -(P.T @ (B[:, 0, 1, 1] + B[:, 1, 1, 1] - 1.0))
    bad = B[:, 2, 1, 1] != B[:, 0, 1, 1]
    print(f'  {n} triples, {P.shape[1]} variables, {E.shape[0]} rows ({Q.time.time() - Q.t0:.0f}s)', flush=True)
    if os.environ.get('GPU'):
        v, up, x, r = Q.gpu_solve(c, E, None)
        return v, (P @ x)[bad].sum(), f'{v:.7f} (dual {-(c @ x):.7f}, in floating point <= {up:.7f}, kkt {r.kkt:.1e}, {r.iterations} iterations)'
    E = sp.vstack([E, sp.csr_matrix(np.ones((1, P.shape[1])))]).tocsc()
    s = linprog(c, A_eq=E, b_eq=np.r_[np.zeros(E.shape[0] - 1), 1], bounds=(0, None), method='highs-ipm', options=dict(time_limit=float(os.environ.get('LIMIT', 60))))
    return (None, None, s.message) if s.x is None else (-s.fun, (P @ s.x)[bad].sum(), f'{-s.fun:.7f}')


def main():
    name, N = sys.argv[1], int(sys.argv[2])
    A3 = Q.windows3()
    cl, orb = Q.classes_of(A3)
    p2 = Q.possible(A3[:, 1], A3[:, 0])
    gone = [] if name == 'none' else json.load(open(os.path.join(Q.ROOT, 'results/three-generations/classes_removed.json')))[name]
    k = np.flatnonzero(~np.isin(cl, gone))
    gpu = os.environ.pop('GPU', None)
    two = lambda k: Q.run(3, '', A3[k], orb[k], False, ('time',), say=False)['time']   # noqa: E731
    r = two(k)
    if N and N < len(k):
        k = k[r[3] <= np.sort(r[3])[N - 1] + 1e-12]
        r = two(k)
    q = k[p2[k]]
    one = Q.run(3, '', A3[q], orb[q], True, say=False).get('no tie')
    print(f'set {name}, {len(gone)} classes removed: {len(k)} windows, {len(q)} of period 2; period 2: {None if one is None else round(one[0], 7)}; two generations: {r[0]:.7f} '
          f'({Q.time.time() - Q.t0:.0f}s)', flush=True)
    if gpu:
        os.environ['GPU'] = gpu
    v, b, text = solve3(triples(A3[k]))
    print(f'  three generations, link {os.environ.get("LINK", "full")}: {text}' + ('' if b is None else f'; F(F(x)) != x at {b:.4f} of the cells') + f' ({Q.time.time() - Q.t0:.0f}s)', flush=True)


if __name__ == '__main__':
    main()
