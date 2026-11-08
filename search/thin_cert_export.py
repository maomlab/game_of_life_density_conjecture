"""Stage 3 prototype: an exact integer certificate of the coupled A2 thin LP on actual keys.

From a saved solution of p2_wide_thin.py (SAVE=..., with its _index.npz), for W = 3 and height k:
round h_V and z to the grid 1/Q, compute h_H exactly by Bellman-Ford on the horizontal key graph
at the smallest target c (grid 1/D, D = 4WQ for even k, 2WQ for odd k) at which it converges, and
export tables on ACTUAL keys (signs applied, no canonicalization needed by a checker):
  gH[L]  : 2-column keys (k rows of 4 bits: bit i + 2t of row r at 4r)      units 1/D
  hV[T]  : 3-column keys of k-1 rows (6 bits per row: bit i + 3t, row r at 6r) units 1/D
  zq[s]  : 3x3 windows (3 rows of 6 bits, row r at 6r)                       units 1/D
such that for every allowed word w (rows w_0..w_{k-1}, 6 bits each)
  D*val(w) - cD + hV[w_1..w_{k-1}] - hV[w_0..w_{k-2}] + sum_j zq[w_j w_{j+1} w_{j+2}]
     + gH[R(w)] - gH[L(w)] <= 0,
val(w) = mean density of the middle row (two middle rows for even k).  Then verifies every word
independently with exact integers.  Output: logs/thincoupled/cert3x{k}.npz and a summary line.
usage: [Q=2^20] python3 thin_cert_export.py K SOLUTION.npy   (run from search/)"""
import os
import sys
import time
from fractions import Fraction
import numpy as np
from p2_wide_thin import setup, words, canon_keys, pack, square_orbit, square_rot_inv
from thin_repair import bf_block, pred_cycles


def keys_of(x, k):
    """Actual key codes of words x (n, k) of 6-bit rows."""
    lm = 0b11
    left = (x & lm) | ((x >> 3) & lm) << 2
    right = ((x >> 1) & lm) | ((x >> 4) & lm) << 2
    L = pack(left.astype(np.int64), 4)[:, 0]
    R = pack(right.astype(np.int64), 4)[:, 0]
    T = pack(x[:, 1:].astype(np.int64), 6)[:, 0]
    B = pack(x[:, :-1].astype(np.int64), 6)[:, 0]
    return left, right, L, R, T, B


def main():
    k, sol = int(sys.argv[1]), sys.argv[2]
    Q = int(os.environ.get('Q', str(1 << 20)))
    Wd = 3
    D = (4 * Wd if k % 2 == 0 else 2 * Wd) * Q
    t0 = time.time()
    ix = np.load(sol.replace('.npy', '_index.npz'))
    oH, oV, orbs = ix['oH'][:, 0], ix['oV'][:, 0], ix['orbs'][:, 0]
    xs = np.load(sol)
    nH, nV = len(oH), len(oV)
    hH = xs[1:1 + nH]
    HV = np.round(xs[1 + nH:1 + nH + nV] * Q).astype(np.int64)
    Z = np.round(xs[1 + nH + nV:] * Q).astype(np.int64)
    scale = D // Q                                   # hV, zq from units 1/Q to 1/D
    T3 = setup(Wd, 'A2')
    x, N = words(T3, Wd, k, reps_only=False)
    pc = np.array([bin(v).count('1') for v in range(64)])
    v = (pc[x[:, k // 2]] if k % 2 else pc[x[:, k // 2 - 1]] + pc[x[:, k // 2]]) * (D // (2 * Wd) if k % 2 else D // (4 * Wd))
    left, right, L, R, Tk, Bk = keys_of(x, k)
    cl, sl = canon_keys(left.astype(np.int64), 2, 0)
    cr, sr = canon_keys(right.astype(np.int64), 2, 0)
    ct, st = canon_keys(x[:, 1:].astype(np.int64), 3, 2)
    cb, sb = canon_keys(x[:, :-1].astype(np.int64), 3, 2)
    hvT = st * HV[np.searchsorted(oV, ct[:, 0])] * scale
    hvB = sb * HV[np.searchsorted(oV, cb[:, 0])] * scale
    # per actual vertical key: one value
    vk = np.concatenate([Tk, Bk]); vv = np.concatenate([hvT, hvB])
    ukv, iv = np.unique(vk, return_inverse=True)
    hVt = np.zeros(len(ukv), dtype=np.int64); hVt[iv] = vv
    assert (hVt[iv] == vv).all(), "vertical potential not a function of the actual key"
    # rotation term per 3x3 window
    sq = np.concatenate([x[:, j:j + 3] for j in range(k - 2)]).astype(np.int64)
    sqc = pack(sq, 6)[:, 0]
    us, isq = np.unique(sqc, return_inverse=True)
    first = np.zeros(len(us), dtype=np.int64); first[isq] = np.arange(len(isq))
    ur = sq[first]
    zq = (Z[np.searchsorted(orbs, square_orbit(ur, 3)[:, 0])] - Z[np.searchsorted(orbs, square_orbit(square_rot_inv(ur, 3), 3)[:, 0])]) * scale
    zsum = zq[isq].reshape(k - 2, N).sum(axis=0)
    base = v + hvT - hvB + zsum                       # D * omega(w) + cD
    # horizontal keys and Bellman-Ford
    ukh, ih = np.unique(np.concatenate([L, R]), return_inverse=True)
    Li, Ri = ih[:N].astype(np.int64), ih[N:].astype(np.int64)
    g0 = np.full(len(ukh), -np.inf)
    np.maximum.at(g0, Li, sl * hH[np.searchsorted(oH, cl[:, 0])])
    np.maximum.at(g0, Ri, sr * hH[np.searchsorted(oH, cr[:, 0])])
    print(f"3x{k}: {N} words, {len(ukh)} horizontal keys, {len(ukv)} vertical keys, {len(us)} 3x3 windows; "
          f"solver value {xs[0]:.9f}; D = {D} ({time.time() - t0:.0f}s)", flush=True)
    c_lo = int(np.ceil(xs[0] * D))
    for cD in [c_lo + d for d in (0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 1024, 4096)]:
        w = base - cD
        g = np.floor(g0 * D).astype(np.int64)
        pred = np.full(len(ukh), -1, dtype=np.int64)
        conv = False
        for blk in range(200):
            if bf_block(Ri, Li, w, g, pred, 16) == 0:
                conv = True
                break
            fe, offs = pred_cycles(pred, Ri, len(ukh))
            if any(w[fe[offs[i]:offs[i + 1]]].sum() > 0 for i in range(len(offs) - 1)):
                break
        if conv:
            break
        print(f"  c = {cD}/{D}: positive cycle", flush=True)
    assert conv, "no target converged"
    c = Fraction(cD, D)
    # independent exact verification on every word
    gL, gR = g[Li], g[Ri]
    lhs = base - cD + gR - gL
    print(f"  exact certificate at c = {cD}/{D} = {float(c):.9f}: max over {N} words of the left side = {lhs.max()} "
          f"(must be <= 0); tight words {(lhs == 0).sum()}", flush=True)
    assert lhs.max() <= 0
    out = f'logs/thincoupled/cert3x{k}.npz'
    np.savez(out, D=D, cD=cD, hkeys=ukh, gH=g, vkeys=ukv, hV=hVt, sq=us, zq=zq)
    rng = lambda a: (int(a.min()), int(a.max()))
    print(f"  saved {out}: gH range {rng(g)}, hV range {rng(hVt)}, zq range {rng(zq)}, distinct values "
          f"gH {len(np.unique(g))}, hV {len(np.unique(hVt))}, zq {len(np.unique(zq))} ({time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    main()
