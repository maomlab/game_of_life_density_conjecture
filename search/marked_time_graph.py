"""The best f and Theta for a point whose h, phi and wide ties are fixed (2026-12-29, ROADMAP H.1; R1 of the guidance note paper/allperiod_03_parallel_certs_roadmap).

A row that reads says h_w - h_v + Phi + chi + W + f_B + Theta_X - Theta_Y <= eta.  With M_i the largest value of h_w - h_v + Phi + chi + W over the rows of block i, and f free up to its mean 0 over the
eight images of a block, f and Theta exist iff L_O + Theta_X - Theta_Y <= eta for every orbit O, L_O the mean of M over the eight images: a potential on the graph of the pair classes, so
    the least eta is the largest mean of L over the directed cycles of that graph.
By turns with the spatial step (h free, all else fixed: the largest cycle mean of the strip graph) this is a descent in two blocks; it may stop above the optimum.
usage: marked_time_graph.py GRAPH POINT.npz ROUNDS        all in main memory, for graphs up to some 10^8 rows; build bin/liblongest.so (csrc/longest.c)"""
import ctypes
import os
import sys
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'src'), os.path.join(ROOT, 'search')]


def read(g, p):
    """per row: source, target, whether it reads, the block (number in codes), and its part without h, f, Theta, eta"""
    import marked_graph as MG
    import marked_lp as ML
    import strip_sym as SY
    from gol_density import strips as S
    T, ed, Z = ML.load_table(g), MG.load(g), np.load(p)
    TOP, BOT = S._topbot()
    top, tb = np.asarray(TOP, dtype=np.int64), np.array([SY.flip_pair(int(q)) for q in BOT], dtype=np.int64)
    deg = ed['deg'].astype(np.int64)
    v, by, dst = np.repeat(np.arange(len(deg)), deg), np.asarray(ed['c']).astype(np.int64), np.asarray(ed['dst']).astype(np.int64) & 0x7FFFFFFF
    q, key = ed['blk'][v].astype(np.int64), ed['key'][v].astype(np.uint64)
    c, mp, mq = by & 63, by >> 6 & 1, by >> 7
    su, sl = (q >> 30 & 1 & mp) == 1, (q >> 31 & 1 & mq) == 1
    sil = su | sl
    b, a = q >> 6 & 63, q >> 12 & 63
    n = sum(((l >> 3) >> r) & 1 for l in (a, b, c) for r in (0, 1, 2)) - (b >> 4 & 1)
    own = ((n == 3) | ((n == 2) & (b >> 4 & 1 == 1))).astype(np.int64) ^ (b >> 1 & 1)
    k1, k2 = (key >> np.uint64(25)).astype(np.int64) & 0x1FFFFFF, key.astype(np.int64) & 0x1FFFFFF
    phi = Z['phi'].ravel()
    i1, i2 = k1 * 64 + np.where(sil, c, top[c] | mp << 4 | own << 5), k2 * 64 + np.where(sil, c, tb[c] | mq << 4 | own << 5)
    w = np.where(sl, 0, phi[i1]) + np.where(su, 0, phi[i2])
    code = (q & 0x3FFFFFFF) << 3 | mp | own << 1 | mq << 2
    w += np.where(sil, 0, (b >> 1 & 1) + (b >> 4 & 1) - 1)
    if 'wide' in Z.files:
        at, sg, ids = ML.FourTies.columns(int(Z['wide_n']))
        A = Z['wide'][at] * sg
        hist, ab = ML.FourTies.history(ed['blk'])[v], b
        hx, hy = (hist >> np.uint64(32)).astype(np.int64), (hist & np.uint64(0xFFFFFFFF)).astype(np.int64)
        w += np.where(sil, 0, A[hx * 8 + (c & 7)] - A[hy * 8 + (c >> 3) + ((ab & 7 ^ (mp | own << 1 | mq << 2)) << 18)] + A[(1 << 21) + hx * 64 + c])
    return ed, T, Z, v, dst, ~sil, code, w


def cycle_mean(n, dst, w, reads, lo, hi, first, h=None, tol=2e-6, most=int(os.environ.get('MOST_SWEEPS', '1500'))):
    """the least eta (within tol) with h[dst] + w - eta * reads <= h[source] on all rows (sorted by source), and h.  A trial that has not settled after `most` sweeps counts as not possible: the answer is
    an upper bound of the largest cycle mean, and the h that comes with it is good"""
    lib = ctypes.CDLL(os.path.join(ROOT, 'bin', 'liblongest.so'))
    lib.longest.restype = ctypes.c_int64
    p = lambda a: ctypes.c_void_p(a.ctypes.data)     # noqa: E731
    first, dst = np.append(first, len(w)).astype(np.int64), dst.astype(np.int32)

    def tried(eta, x):
        x, c = np.array(x, dtype=np.float64), np.ascontiguousarray(w - eta * reads)
        k = lib.longest(ctypes.c_int64(n), p(first), p(dst), p(c), p(x), ctypes.c_int64(most), ctypes.c_double(1e-11), ctypes.c_double(100.0))
        return x - x.min() if k > 0 else None
    h = np.zeros(n) if h is None else h
    while (best := tried(hi, h)) is None:
        lo, hi = hi, hi + 2 * max(hi - lo, 1e-3)
    while hi - lo > tol:
        eta = (lo + hi) / 2
        x = tried(eta, best)
        lo, hi, best = (eta, hi, best) if x is None else (lo, eta, x)
    return hi, best


def main(g, p, rounds):
    import marked_lp as ML
    t0 = time.time()
    say = lambda m: print(f'{m} ({time.time() - t0:.0f}s)', flush=True)     # noqa: E731
    ed, T, Z, v, dst, rd, code, w = read(g, p)
    first = np.concatenate([[0], np.cumsum(ed['deg'].astype(np.int64))[:-1]])
    codes, at = np.unique(code[rd], return_inverse=True)
    codes, back = np.unique(ML.images(codes)[:2].min(axis=0), return_inverse=True)       # the graph is folded: a row stands for its vertical flip too, with the same values
    at, im = back[at], ML.images(codes)
    im = ML.images(im.ravel())[:2].min(axis=0).reshape(im.shape)
    full = np.isin(im, codes).all(axis=0)
    pos = np.searchsorted(codes, im)
    rep = np.flatnonzero((im.min(axis=0) == codes) & full)                    # one block of every orbit
    x, y, m = ML.planes(codes)
    A, B = ML.pair_class(x, y), ML.pair_class(y, x ^ m)
    nodes, ab = np.unique(np.concatenate([A, B]), return_inverse=True)
    X, Y = ab[:len(codes)], ab[len(codes):]
    say(f'{len(v)} rows, {int(rd.sum())} read; {len(codes)} blocks, {len(rep)} orbits ({int((~full).sum())} blocks with an image that no row reads); time graph: {len(nodes)} classes, {len(np.unique(X[rep] * len(nodes) + Y[rep]))} different arcs')
    # the f and Theta of the point
    cs = codes
    j = np.minimum(np.searchsorted(Z['cosets'], cs), len(Z['cosets']) - 1)
    u = np.where(Z['cosets'][j] == cs, Z['u'][j], 0.0)
    f = u - u[pos].mean(axis=0)
    k = np.minimum(np.searchsorted(Z['pairs'], nodes), len(Z['pairs']) - 1)
    th = np.where(Z['pairs'][k] == nodes, Z['theta'][k], 0.0)
    h, reads = Z['h'].copy(), rd.astype(float)
    say(f'the point: eta {float(Z["eta"]):.7f}, dual {float(Z["dual"]):.7f}, kkt {float(Z["kkt"]):.1e}')
    for r in range(rounds + 1):
        ww = w.copy()
        ww[rd] += (f + th[X] - th[Y])[at]
        res = h[dst] - h[v] + ww
        if r == 0:
            say(f'  as it is: largest residual of a row that reads {res[rd].max():.6f}, of a silent one {res[~rd].max():.1e}')
        eta, h = cycle_mean(len(h), dst, ww, reads, (float(Z['dual']) if r == 0 else eta) - 1e-3, (float(Z['dual']) + 1e-3) if r == 0 else eta + 1e-9, first, h)
        say(f'round {r}: h free: {eta:.7f}')
        if r == rounds:
            break
        val = (h[dst] - h[v] + w)[rd]
        M = np.full(len(codes), -np.inf)
        np.maximum.at(M, at, val)
        L = M[pos].mean(axis=0)
        o = np.argsort(X[rep], kind='stable')
        xs, ys, l = X[rep][o], Y[rep][o], L[rep][o]
        # sources need an arc: add loops of weight -1 (they are never tight)
        xs, ys, l = np.concatenate([xs, np.arange(len(nodes))]), np.concatenate([ys, np.arange(len(nodes))]), np.concatenate([l, -np.ones(len(nodes))])
        o = np.argsort(xs, kind='stable')
        xs, ys, l = xs[o], ys[o], l[o]
        st = np.flatnonzero(np.r_[True, xs[1:] != xs[:-1]])
        e2, H = cycle_mean(len(nodes), ys, l, np.ones(len(l)), eta - 0.01, eta + 1e-9, st)      # H[Y] + L - eta <= H[X]: Theta = -H
        th = -H
        f = L - M
        assert abs(f[pos].mean(axis=0)).max() < 1e-9
        say(f'round {r}: f and Theta free: {e2:.7f}')


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]))
