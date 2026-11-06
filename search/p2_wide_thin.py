"""Option A4 (ROADMAP "Toward a full proof"): thin LPs W columns wide, with the rotation coupled in.

Pair windows of W columns and k rows (W = 3 or 4, k >= W), every 3x3 sub-window admissible and,
with SECTOR=A2 (default), in the A2 allowed set.  LP as in p2_thin_support.py: horizontal transfer
on the (W-1)-column keys, vertical transfer on the (k-1)-row keys, symmetry reduction under the
shape group (left-right mirror, up-down flip, phase exchange).  The density is read as the mean of
the middle row (two middle rows for even k), the same expectation for every consistent
pseudo-measure.
ROT=1 couples in the rotation by 90 degrees: a maximizing measure can be taken invariant under the
8 symmetries of the square, so the marginal on W x W sub-windows is invariant under the rotation.
In the certificate: F(w) = sum over the W x W sub-windows s of w of z[orbit(s)] - z[orbit(rot^-1 s)],
orbits under the shape group; F is invariant under the shape group (the rotation normalizes it).
For W = 3 this is p2_thin_rot.py's coupling; for W = 4 it also couples 3x4 with 4x3 sub-windows.
Rows are stored as uint8 (2W <= 8 bits), words up to 64 bits packed.
usage: [W=4] [SECTOR=A2|full] [ROT=1] python3 p2_wide_thin.py K [K ...]   (run from search/)"""
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables


def setup(Wd, sector):
    _, ok, adm = tables()
    good3 = adm.copy()
    if sector == 'A2':
        ok2 = ok.copy()
        ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
        good3 &= ok2
    nr = 1 << (2 * Wd)
    r = np.arange(nr)
    sub = lambda rr, o: ((rr >> o) & 7) | (((rr >> (Wd + o)) & 7) << 3)
    A, B, C = np.meshgrid(r, r, r, indexing='ij')
    valid = np.ones(A.shape, dtype=bool)
    for o in range(Wd - 2):
        code = np.zeros(A.shape, dtype=np.int64)
        for jj, R in enumerate((A, B, C)):
            s = sub(R, o)
            code |= (s & 7) << (3 * jj)
            code |= ((s >> 3) & 7) << (9 + 3 * jj)
        valid &= good3[code]
    return valid


def row_maps(m):
    """Mirror and phase maps on rows of m cells x 2 phases (bit i + m t)."""
    r = np.arange(1 << (2 * m))
    mir = np.zeros_like(r)
    for t in (0, 1):
        for i in range(m):
            mir |= ((r >> (i + m * t)) & 1) << (m - 1 - i + m * t)
    pha = (r >> m) | ((r & ((1 << m) - 1)) << m)
    return mir, pha


def pack(rows, bits):
    out = np.zeros(len(rows), dtype=np.uint64)
    for j in range(rows.shape[1]):
        out |= rows[:, j].astype(np.uint64) << np.uint64(bits * j)
    return out


def group_images(rows, m):
    """Images of the words (n, k) of m-cell rows under the 8 shape-group elements (a, b, c)."""
    mir, pha = row_maps(m)
    out = []
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                x = rows
                if a:
                    x = mir[x]
                if b:
                    x = pha[x]
                if c:
                    x = x[:, ::-1]
                out.append(((a, b, c), x))
    return out


def canon_keys(rows, m, odd):
    """Canonical packed code and sign (0 if forced to h = 0) of keys given as rows (n, k) of m cells."""
    best, imgs = None, []
    for g, x in group_images(rows, m):
        p = pack(x, 2 * m)
        imgs.append((p, -1 if g[odd] else 1))
        best = p if best is None else np.minimum(best, p)
    sign = np.zeros(len(best), dtype=np.int64)
    conflict = np.zeros(len(best), dtype=bool)
    for p, s in imgs:
        hit = p == best
        conflict |= hit & (sign == -s)
        sign = np.where(hit & (sign == 0), s, sign)
    sign[conflict] = 0
    return best, sign


def words(valid, Wd, k, chunk=1 << 21):
    """Orbit representatives (uint8 rows) of the k-row words, extending (k-1)-row words in chunks."""
    nr = valid.shape[0]
    nxt = [np.flatnonzero(valid[a // nr, a % nr]).astype(np.uint8) for a in range(nr * nr)]
    w = np.argwhere(valid).astype(np.uint8)
    for kk in range(4, k):
        last = w[:, -2].astype(np.int64) * nr + w[:, -1]
        cnt = np.array([len(nxt[a]) for a in last])
        w = np.column_stack([np.repeat(w, cnt, axis=0), np.concatenate([nxt[a] for a in last])])
    reps, nall = [], 0
    for s0 in range(0, len(w), chunk):
        x = w[s0:s0 + chunk]
        last = x[:, -2].astype(np.int64) * nr + x[:, -1]
        cnt = np.array([len(nxt[a]) for a in last])
        x = np.column_stack([np.repeat(x, cnt, axis=0), np.concatenate([nxt[a] for a in last])]) if k > 3 else x
        nall += len(x)
        code = pack(x, 2 * Wd)
        best = code.copy()
        for g, y in group_images(x, Wd)[1:]:
            best = np.minimum(best, pack(y, 2 * Wd))
        reps.append(x[code == best])
        if k == 3:
            break
    return np.concatenate(reps), nall


def square_codes(x, Wd, j):
    """Packed W x W sub-window at rows j .. j+W-1 (rows of W cells)."""
    return pack(x[:, j:j + Wd], 2 * Wd)


def square_rot_inv(codes, Wd):
    """rot^-1 of packed W x W codes (cell (i, r, t) at bit i + W t + 2W r); (i, r) -> (r, W-1-i)."""
    out = np.zeros_like(codes)
    for r in range(Wd):
        for i in range(Wd):
            for t in (0, 1):
                src = np.uint64(i + Wd * t + 2 * Wd * r)
                dst = np.uint64(r + Wd * t + 2 * Wd * (Wd - 1 - i))
                out |= ((codes >> src) & np.uint64(1)) << dst
    return out


def square_orbit(codes, Wd):
    rows = np.stack([((codes >> np.uint64(2 * Wd * r)) & np.uint64((1 << (2 * Wd)) - 1)).astype(np.int64)
                     for r in range(Wd)], axis=1)
    best = None
    for g, y in group_images(rows, Wd):
        p = pack(y, 2 * Wd)
        best = p if best is None else np.minimum(best, p)
    return best


def solve(Wd, k, sector, rot, valid):
    t0 = time.time()
    x, nall = words(valid, Wd, k)
    N = len(x)
    pc = np.array([bin(v).count('1') for v in range(1 << (2 * Wd))])
    if k % 2:
        val = pc[x[:, k // 2]] / (2 * Wd)
    else:
        val = (pc[x[:, k // 2 - 1]] + pc[x[:, k // 2]]) / (4 * Wd)
    lmask = (1 << (Wd - 1)) - 1
    left = (x & lmask) | ((x >> Wd) & lmask) << (Wd - 1)
    right = ((x >> 1) & lmask) | ((x >> (Wd + 1)) & lmask) << (Wd - 1)
    cL, sL = canon_keys(left.astype(np.int64), Wd - 1, 0)
    cR, sR = canon_keys(right.astype(np.int64), Wd - 1, 0)
    cT, sT = canon_keys(x[:, 1:].astype(np.int64), Wd, 2)
    cB, sB = canon_keys(x[:, :-1].astype(np.int64), Wd, 2)
    oH, colH = np.unique(np.r_[cL, cR], return_inverse=True)
    oV, colV = np.unique(np.r_[cT, cB], return_inverse=True)
    nH, nV = len(oH), len(oV)
    r = np.arange(N)
    rows = [r] * 5
    cols = [np.zeros(N, dtype=np.int64), 1 + colH[:N], 1 + colH[N:], 1 + nH + colV[:N], 1 + nH + colV[N:]]
    vals = [-np.ones(N), -sL.astype(float), sR.astype(float), sT.astype(float), -sB.astype(float)]
    nZ = 0
    if rot:
        sq = [square_codes(x, Wd, j) for j in range(k - Wd + 1)]
        u, inv = np.unique(np.concatenate(sq), return_inverse=True)
        o1 = square_orbit(u, Wd)
        o2 = square_orbit(square_rot_inv(u, Wd), Wd)
        orbs, oi = np.unique(np.r_[o1, o2], return_inverse=True)
        z1, z2 = oi[:len(u)], oi[len(u):]
        nZ = len(orbs)
        for j in range(len(sq)):
            ii = inv[j * N:(j + 1) * N]
            rows += [r, r]
            cols += [1 + nH + nV + z1[ii], 1 + nH + nV + z2[ii]]
            vals += [np.ones(N), -np.ones(N)]
    nv = 1 + nH + nV + nZ
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    A.sum_duplicates()
    A.eliminate_zeros()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", os.environ.get('SOLVER', 'ipm'))
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", 1e-10)
    inf = highspy.kHighsInf
    Lp = highspy.HighsLp()
    Lp.num_col_, Lp.num_row_ = nv, N
    c = np.zeros(nv); c[0] = 1
    Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = c, np.full(nv, -inf), np.full(nv, inf)
    Lp.row_lower_, Lp.row_upper_ = np.full(N, -inf), -val
    Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    Lp.a_matrix_.value_ = A.data
    t1 = time.time()
    h.passModel(Lp)
    h.run()
    v = h.getSolution().col_value[0]
    print(f"{Wd}x{k} {sector}{' + rotation' if rot else ''}: {nall} words, {N} orbit rows, {nv} variables "
          f"({nZ} rotation); value {v:.6f} ({h.modelStatusToString(h.getModelStatus())}; setup {t1 - t0:.0f}s, "
          f"LP {time.time() - t1:.0f}s)", flush=True)
    return v


def main():
    Wd = int(os.environ.get('W', '4'))
    sector = os.environ.get('SECTOR', 'A2')
    rot = os.environ.get('ROT', '1') == '1'
    valid = setup(Wd, sector)
    for k in map(int, sys.argv[1:]):
        solve(Wd, k, sector, rot, valid)


if __name__ == '__main__':
    main()
