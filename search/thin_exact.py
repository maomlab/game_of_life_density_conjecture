"""Option 2 (ROADMAP "The glue-free sector certifies at 3x11"): an exact certificate from an
approximate one.

A certificate of the thin LP of p2_wide_thin.py (value c, horizontal potentials h_H, vertical
potentials h_V, rotation terms z) is valid iff for every word w (all words, not orbit
representatives)
    val(w) - c + sT h_V(T) - sB h_V(B) + F_z(w) + g(R) - g(L) <= 0,      g(key) = s h_H[orbit(key)].
Fix h_V and z, rounded to multiples of 1/Q, and the target c: with the weight
omega(w) = val(w) - c + sT h_V(T) - sB h_V(B) + F_z(w), an exact g exists iff the graph on the
horizontal keys with an edge R(w) -> L(w) of weight omega(w) has no positive cycle, and then g is the
longest-path potential (Bellman-Ford, in integers: everything is a multiple of 1/(6Q) for W = 3).
Warm start: the solver's own h_H.  Result: an exact rational certificate of value c, or a positive
cycle (a violated inequality on h_V and z, for the cutting-plane repair).
usage: [W=3] [SECTOR=A2] [ROT=1] [Q=2^24] python3 thin_exact.py K CERT.npy C_NUM/C_DEN [...]   (run from search/)"""
import os
import sys
import time
from fractions import Fraction
import numpy as np
import numba
from p2_wide_thin import setup, build_lp, words, canon_keys, pack, square_orbit, square_rot_inv

MAXPASS = int(os.environ.get('MAXPASS', '4000'))


@numba.njit(cache=True)
def bellman_ford(src, dst, w, g, maxpass):
    """Longest-path relaxation g[dst] >= g[src] + w, in place; returns passes used (maxpass + 1 if
    still changing: a positive cycle, or too slow) and the predecessor edge of each node."""
    n = g.shape[0]
    pred = np.full(n, -1, dtype=np.int64)
    for p in range(maxpass):
        changed = False
        for e in range(src.shape[0]):
            v = g[src[e]] + w[e]
            if v > g[dst[e]]:
                g[dst[e]] = v
                pred[dst[e]] = e
                changed = True
        if not changed:
            return p + 1, pred
    return maxpass + 1, pred


def find_cycle(pred, src, dst, n):
    """A cycle in the predecessor graph (exists after a non-converging run), as a list of edges."""
    seen = np.full(n, -1, dtype=np.int64)
    for start in range(n):
        if pred[start] < 0 or seen[start] >= 0:
            continue
        v, path = start, []
        while v >= 0 and seen[v] < 0:
            seen[v] = start
            e = pred[v]
            if e < 0:
                break
            path.append(e)
            v = src[e]
        if v >= 0 and seen[v] == start and pred[v] >= 0:
            cyc, u = [], v
            while True:
                e = pred[u]
                cyc.append(e)
                u = src[e]
                if u == v:
                    return cyc
    return None


def main():
    Wd = int(os.environ.get('W', '3'))
    sector = os.environ.get('SECTOR', 'A2')
    rot = os.environ.get('ROT', '1') == '1'
    Q = int(os.environ.get('Q', str(1 << 24)))
    k, cert = int(sys.argv[1]), sys.argv[2]
    targets = [Fraction(t).limit_denominator(10 ** 12) for t in sys.argv[3:]] or [Fraction(1, 2)]
    t0 = time.time()
    T = setup(Wd, sector)
    lp = build_lp(Wd, k, rot, T, matrix=False)
    oH, oV, orbs = lp['oH'][:, 0], lp['oV'][:, 0], lp['orbs'][:, 0] if rot else None
    nH, nV = len(oH), len(oV)
    xs = np.load(cert)
    assert len(xs) == lp['nv'], (len(xs), lp['nv'])
    del lp
    hH = xs[1:1 + nH]
    HV = np.round(xs[1 + nH:1 + nH + nV] * Q).astype(np.int64)
    Z = np.round(xs[1 + nH + nV:] * Q).astype(np.int64) if rot else None
    S = 2 * Wd * Q                                     # unit 1/S: val is a multiple of 1/(2W)
    print(f"3x{k}: certificate value {xs[0]:.9f}; h_V, z rounded to 1/{Q} ({time.time() - t0:.0f}s)", flush=True)
    allw, nall = words(T, Wd, k, reps_only=False)
    N = len(allw)
    pc = np.array([bin(v).count('1') for v in range(1 << (2 * Wd))])
    lmask = (1 << (Wd - 1)) - 1
    Lc = np.empty(N, dtype=np.uint64); Rc = np.empty(N, dtype=np.uint64)
    om = np.empty(N, dtype=np.int64)                   # S * (omega + c)
    g0L = np.empty(N, dtype=np.float64); g0R = np.empty(N, dtype=np.float64)
    CH = 1 << 22
    for a in range(0, N, CH):
        x = allw[a:a + CH]
        v = pc[x[:, k // 2]] * Q if k % 2 else (pc[x[:, k // 2 - 1]] + pc[x[:, k // 2]]) * Q // 2
        left = ((x & lmask) | ((x >> Wd) & lmask) << (Wd - 1)).astype(np.int64)
        right = (((x >> 1) & lmask) | ((x >> (Wd + 1)) & lmask) << (Wd - 1)).astype(np.int64)
        Lc[a:a + CH] = pack(left, 2 * (Wd - 1))[:, 0]
        Rc[a:a + CH] = pack(right, 2 * (Wd - 1))[:, 0]
        cl, sl = canon_keys(left, Wd - 1, 0)
        cr, sr = canon_keys(right, Wd - 1, 0)
        g0L[a:a + CH] = sl * hH[np.searchsorted(oH, cl[:, 0])]
        g0R[a:a + CH] = sr * hH[np.searchsorted(oH, cr[:, 0])]
        ct, st = canon_keys(x[:, 1:].astype(np.int64), Wd, 2)
        cb, sb = canon_keys(x[:, :-1].astype(np.int64), Wd, 2)
        it, ib = np.searchsorted(oV, ct[:, 0]), np.searchsorted(oV, cb[:, 0])
        assert (oV[it] == ct[:, 0]).all() and (oV[ib] == cb[:, 0]).all()
        f = st * HV[it] - sb * HV[ib]
        if rot:
            for j in range(k - Wd + 1):
                sq = x[:, j:j + Wd].astype(np.int64)
                o1 = np.searchsorted(orbs, square_orbit(sq, Wd)[:, 0])
                o2 = np.searchsorted(orbs, square_orbit(square_rot_inv(sq, Wd), Wd)[:, 0])
                f += Z[o1] - Z[o2]
        om[a:a + CH] = v + (2 * Wd) * f
    del allw
    keys, inv = np.unique(np.concatenate([Lc, Rc]), return_inverse=True)
    n = len(keys)
    Li, Ri = inv[:N].astype(np.int64), inv[N:].astype(np.int64)
    del inv, Lc, Rc
    g0 = np.full(n, -np.inf)
    np.maximum.at(g0, Li, g0L)                         # the solver's potential, per actual key
    np.maximum.at(g0, Ri, g0R)
    del g0L, g0R
    print(f"  {N} words, {n} horizontal keys; edge weights built ({time.time() - t0:.0f}s)", flush=True)
    for c in targets:
        num = -((-c.numerator * S) // c.denominator)       # round the target up to the grid 1/S
        c = Fraction(num, S)
        w = om - num
        g = np.floor(g0 * S).astype(np.int64)
        t1 = time.time()
        passes, pred = bellman_ford(Ri, Li, w, g, MAXPASS)
        if passes <= MAXPASS:
            print(f"  c = {c} = {float(c):.9f}: Bellman-Ford converged in {passes} passes: EXACT CERTIFICATE "
                  f"(h_V, z in 1/{Q}, h_H in 1/{S}) ({time.time() - t1:.0f}s)", flush=True)
        else:
            cyc = find_cycle(pred, Ri, Li, n)
            msg = ''
            if cyc:
                tot = int(w[cyc].sum())
                msg = f"; a cycle of {len(cyc)} words with excess {tot}/{S} = {tot / S:.3e} (mean {tot / S / len(cyc):.3e})"
            print(f"  c = {c} = {float(c):.9f}: no convergence in {MAXPASS} passes{msg} ({time.time() - t1:.0f}s)", flush=True)


if __name__ == '__main__':
    main()
