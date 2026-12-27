"""The soft exchange: what ties (x, F(x)) to (F(x), F(F(x))) for oscillators of every period (2026-12-27).

For period 2 the law of the pairs (x, F(x)) is invariant under the exchange of the generations.  For any period: if F(F(x)) = x on every cell of a block B, then the pair on B one
generation later is the exchanged one.  Averaged over the generations of an oscillator, for every pair word u on B
    freq(u) <= freq(swap u) + freq(u, and F(F(x)) differs from x somewhere on B).                                                       (*)
The coupling in time (strip_time_lp.py) only says that x and F(x) have the same law on a block; (*) speaks about both generations together and is not a consequence of it.

This file tests (*) on the smallest LPs, 3 x w windows without memory (w = 3, 4, 5), solved by HiGHS or (GPU=1) by PDHG: largest mean excess of a law on the windows that is invariant under shifts and the
eight symmetries, with x and F(x) equal in law on 3 x w blocks ("time"), and with (*) ("soft").  An upper bound for the density of every oscillator with these windows is 1/2 + value/2.

usage: [TIE=v] strip_soft_swap.py W SETS      W = 3, 4, 5; SETS a comma list of all, no69, noG, p2, p2no69
"""
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src')]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
t0 = time.time()


def rule(c, n):
    return (n == 3) | ((c == 1) & (n == 2))


def cells(v, w):
    """bits of the word codes v on 2 generations x 3 rows x w columns: array (len, 2, 3, w); code = sum bit << (t*3*w + 3*j + r), column j, row r"""
    return np.stack([(v >> s) & 1 for s in range(6 * w)], axis=1).reshape(len(v), 2, w, 3).transpose(0, 1, 3, 2).astype(np.int8)


def code(B):
    """code of an array (..., cells) of bits"""
    return (B.astype(np.int64) << np.arange(B.shape[-1])).sum(-1)


def step(X):
    """F on the inner cells of (len, 3, w): the middle row, columns 1..w-2"""
    n = sum(X[:, r, j:X.shape[2] - 2 + j] for r in range(3) for j in range(3)) - X[:, 1, 1:-1]
    return rule(X[:, 1, 1:-1], n).astype(np.int8)


def possible(X, Y):
    """can Y be F(X) on the whole 3 x 3 block, for some cells outside it?  X, Y (len, 3, 3)"""
    ok = np.ones(len(X), bool)
    for r in range(3):
        for j in range(3):
            nb = [(a, b) for a in range(r - 1, r + 2) for b in range(j - 1, j + 2) if (a, b) != (r, j)]
            n = sum(X[:, a, b] for a, b in nb if 0 <= a < 3 and 0 <= b < 3)
            free = sum(not (0 <= a < 3 and 0 <= b < 3) for a, b in nb)
            f = np.stack([rule(X[:, r, j], n + m) for m in range(free + 1)])
            ok &= np.where(Y[:, r, j] == 1, f.any(0), (~f).any(0))
    return ok


def windows3():
    """all 3 x 3 pair windows (x, F(x)): 94 592; returns the cells"""
    v = np.arange(1 << 18)
    A = cells(v, 3)
    ok = possible(A[:, 0], A[:, 1])
    return A[ok]


def d4(A):
    """the eight images of 3 x 3 windows (len, 2, 3, 3)"""
    out = []
    for f in (A, A[:, :, :, ::-1]):
        for k in range(4):
            out.append(np.rot90(f, k, axes=(2, 3)))
    return out


def classes_of(A):
    """class of each window: least code under the square's symmetries and the exchange of the generations; and its D4 orbit"""
    c = np.stack([code(B.reshape(len(B), -1)) for B in d4(A)], axis=1)
    s = np.stack([code(B[:, ::-1].reshape(len(B), -1)) for B in d4(A)], axis=1)
    return np.minimum(c.min(1), s.min(1)), c.min(1)


def main():
    w, sets = int(sys.argv[1]), sys.argv[2].split(',')
    A3 = windows3()
    cl3, orb3 = classes_of(A3)
    p2_ok = possible(A3[:, 1], A3[:, 0])                         # F(F(x)) = x is possible on the block
    print(f'{len(A3)} windows, {p2_ok.sum()} of period 2 in {len(np.unique(cl3[p2_ok]))} classes ({time.time() - t0:.0f}s)', flush=True)
    core = core_classes(A3, cl3)
    for name in sets:
        keep = np.ones(len(A3), bool)
        if name.startswith('p2'):
            keep &= p2_ok
        if name.endswith('no69'):
            keep &= ~np.isin(cl3, core['69'])
        if name.endswith('noG'):
            keep &= ~np.isin(cl3, core['G'])
        run(w, name, A3[keep], orb3[keep], name.startswith('p2'))


def core_classes(A3, cl3):
    """our class codes of the 69 classes and of G+ (135), from the files of the units (class codes of gol_density.pairwin)"""
    from gol_density import pairwin
    f = lambda n: json.load(open(os.path.join(ROOT, 'hpc/units/data', n)))   # noqa: E731
    out = {}
    for k, n in (('69', os.environ.get('CORE69', 'S69_classes.json')), ('G', 'Gplus_135_classes.json')):
        mem = np.asarray(pairwin.class_members([int(r) for r in f(n)]))
        out[k] = np.unique(member_classes(mem, A3, cl3))
        print(f'  {k}: {len(mem)} windows, {len(out[k])} classes', flush=True)
    return out


def member_classes(mem, A3, cl3):
    """mem: codes of gol_density.pairwin, bit (column) + 3 (row) + 9 (generation)"""
    B = np.stack([(mem >> s) & 1 for s in range(18)], axis=1).reshape(len(mem), 2, 3, 3).astype(np.int8)
    assert (step(B[:, 0])[:, 0] == B[:, 1, 1, 1]).all() and (step(B[:, 1])[:, 0] == B[:, 0, 1, 1]).all()
    return classes_of(B)[0]


def eq_law(rows, n, L, R):
    """columns L and R of words (codes) have the same law: one row per word"""
    u, i = np.unique(np.concatenate([L, R]), return_inverse=True)
    i = i.reshape(-1)
    M = sp.coo_matrix((np.r_[np.ones(n), -np.ones(n)], (i, np.r_[np.arange(n), np.arange(n)])), shape=(len(u), n)).tocsr()
    M.eliminate_zeros()
    rows.append(M[np.diff(M.indptr) > 0])


def gpu_solve(c, E, S):
    """max -c x over x >= 0, sum x = 1, E x = 0, S x <= 0, by its dual on the GPU: min y0 with y0 + E^T l + S^T s >= -c, s >= 0.  Returns (primal value of the dual, law)"""
    from gol_density import pdhg
    M = [sp.csr_matrix(np.ones((len(c), 1))), E.T.tocsr()] + ([S.T.tocsr()] if S is not None else [])
    A = -sp.hstack(M).tocsr()
    op = pdhg.SparseOperator(A, c.copy(), np.r_[1.0, np.zeros(A.shape[1] - 1)], device='cuda:0')
    lo = np.full(A.shape[1], -np.inf)
    if S is not None:
        lo[1 + E.shape[0]:] = 0
    op.lo, op.hi = (op.torch.as_tensor(v, device='cuda:0', dtype=op.torch.float64) for v in (lo, np.full(A.shape[1], np.inf)))
    r = pdhg.solve_operator_halpern(op, tol=float(os.environ.get('TOL', 1e-6)), max_iter=int(os.environ.get('MAXIT', 60000)), time_limit=float(os.environ.get('LIMIT', 60)), omega_min=1e-5)
    y = np.asarray(r.y.cpu() if hasattr(r.y, 'cpu') else r.y)
    viol = max(0.0, float((A @ y - c).max()))
    return float(y[0]), float(y[0]) + viol, np.maximum(np.asarray(r.mu.cpu() if hasattr(r.mu, 'cpu') else r.mu), 0), r


def run(w, name, A3, orb3, p2, labels=None, say=True):
    A = A3
    for v in range(4, w + 1):                                   # 3 x v windows: a 3 x (v - 1) window and a 3 x 3 window that agree on two columns
        L, R = code(A[:, :, :, -2:].reshape(len(A), -1)), code(A3[:, :, :, :2].reshape(len(A3), -1))
        o = np.argsort(R, kind='stable')
        lo, hi = np.searchsorted(R[o], L), np.searchsorted(R[o], L, 'right')
        i = np.repeat(np.arange(len(A)), hi - lo)
        j = o[np.repeat(lo, hi - lo) + np.arange(len(i)) - np.repeat(np.cumsum(hi - lo) - (hi - lo), hi - lo)]
        A = np.concatenate([A[i], A3[j][:, :, :, 2:]], axis=3)
    flat = lambda B: code(B.reshape(len(B), -1))                 # noqa: E731
    # variables: orbits of the windows under the symmetries of the 3 x w box (all eight for w = 3); p2: also under the exchange
    if w == 3:
        im = [flat(B) for B in d4(A)]
    else:
        im = [flat(B) for B in (A, A[:, :, :, ::-1], A[:, :, ::-1], A[:, :, ::-1, ::-1])]
    orb = np.min(im, axis=0)
    if p2:
        A_ = A[:, ::-1]
        im2 = [flat(B) for B in (d4(A_) if w == 3 else (A_, A_[:, :, :, ::-1], A_[:, :, ::-1], A_[:, :, ::-1, ::-1]))]
        orb = np.minimum(orb, np.min(im2, axis=0))
    var, of = np.unique(orb, return_inverse=True)
    of = of.reshape(-1)
    size = np.bincount(of)
    n = len(A)
    P = sp.csr_matrix((1.0 / size[of], (np.arange(n), of)), shape=(n, len(var)))      # law on windows from the mass of an orbit
    exc = (A[:, 0, 1, 1] + A[:, 1, 1, 1] - 1).astype(float)
    Z = step(A[:, 1])                                            # F(F(x)) on the inner cells of the middle row
    bad = Z != A[:, 0, 1, 1:-1]
    eq = []
    eq_law(eq, n, flat(A[:, :, :, :-1]), flat(A[:, :, :, 1:]))   # shift to the right
    eq_law(eq, n, flat(A[:, :, :-1]), flat(A[:, :, 1:]))         # shift down
    if w > 3:                                                    # the law on 3 x 3 windows has all eight symmetries
        g = flat(A[:, :, :, :3])
        g90 = flat(np.rot90(A[:, :, :, :3], 1, axes=(2, 3)))
        eq_law(eq, n, g, g90)
    base = sp.vstack(eq + [sp.csr_matrix(np.ones((1, n)))]) @ P
    te = []
    v = min(w, int(os.environ.get('TIE', w)))                    # the coupling in time on 3 x v blocks: TIE=v, else as wide as the window
    eq_law(te, n, flat(A[:, 0, :, :v]), flat(A[:, 1, :, :v]))
    T = te[0] @ P
    soft = []
    for m in range(1, w - 1):                                    # (*) on 2 x m blocks, columns 1..m of the box, all of whose cells show F(F(x)) in the band where their row is the middle
        U = A[:, :, 0:2, 1:1 + m]
        D = A[:, :, 1:3, 1:1 + m]
        b = bad[:, :m].any(1)
        us, ut, ud = flat(U), flat(U[:, ::-1]), flat(D)
        words = np.unique(np.r_[us, ut, ud])
        k = lambda c: np.searchsorted(words, c)                  # noqa: E731
        M = lambda c, v: sp.csr_matrix((v, (k(c), np.arange(n))), shape=(len(words), n))   # noqa: E731
        one = np.ones(n)
        # u as the upper pair (rows 0, 1): its row 1 is the middle; u as the lower pair (rows 1, 2): its first row is the middle.  The law of u is the same in both places
        soft.append((M(us, one) - M(ut, one) - M(us, b * one) - M(ud, b * one)) @ P)
    c = -(P.T @ exc)
    out = {}
    if say:
        print(f'{name}, 3 x {w}: {n} windows, {len(var)} variables ({time.time() - t0:.0f}s)', flush=True)
    for lab, tie, ub in (('no tie', False, False), ('time', True, False), ('soft', False, True), ('time + soft', True, True)):
        if p2 and lab != 'no tie' or labels and lab not in labels:
            continue
        E = sp.vstack([base, T]) if tie else base
        rhs = np.zeros(E.shape[0])
        rhs[base.shape[0] - 1] = 1
        if os.environ.get('GPU'):
            v, up, x, r = gpu_solve(c, sp.vstack([base[:-1], T]) if tie else base[:-1], sp.vstack(soft) if ub else None)
            law = P @ x
            out[lab] = (v, law, A)
            print(f'  {lab:12s} value {v:.7f} (dual {-(c @ x):.7f}, certified in floating point <= {up:.7f}, kkt {r.kkt:.1e}, {r.iterations} its); '
                  f'F(F(x)) != x at {law[bad[:, 0]].sum():.4f} of the cells ({time.time() - t0:.0f}s)', flush=True)
            continue
        r = linprog(c, A_eq=E.tocsc(), b_eq=rhs, A_ub=sp.vstack(soft).tocsc() if ub else None, b_ub=np.zeros(sum(s.shape[0] for s in soft)) if ub else None,
                    bounds=(0, None), method=os.environ.get('METHOD', 'highs-ipm' if w > 3 else 'highs'), options=dict(time_limit=float(os.environ.get('LIMIT', 200))))
        if r.x is None:
            print(f'  {lab:12s} no solution: {r.message} ({time.time() - t0:.0f}s)', flush=True)
            continue
        law = P @ r.x
        out[lab] = (-r.fun, law, A, r.lower.marginals[of])
        say and print(f'  {lab:12s} value {-r.fun:.7f}, density <= {0.5 - r.fun / 2:.7f}; F(F(x)) != x at {law[bad[:, 0]].sum():.4f} of the cells ({time.time() - t0:.0f}s)', flush=True)
    return out


if __name__ == '__main__':
    main()
