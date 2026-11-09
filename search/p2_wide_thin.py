"""Option A4 (ROADMAP "Toward a full proof"): thin LPs W columns wide, with the rotation coupled in.

Pair windows of W columns and k rows (W = 3 to 6, k >= W), every 3x3 sub-window admissible and,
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
Rows are stored as uint8 (uint16 for W >= 5); codes are packed in one or two 64-bit words.
VERIFY=1 evaluates the solver's certificate on every row (bound = value + largest violation),
SAVE=file.npy keeps it; SOLVER=pdlp with PDLP_TOL sets the duality-gap tolerance; LOGFILE=f logs
the solver's progress.
HKEY=h, VKEY=v: transfers on the centred h rows (horizontal) and v rows (vertical) only (fewer
variables; value >= the full LP).
EXTRA=0x..,0x.. adds classes to A2 (any number of occurrences); CLASSES=file.json restricts to
listed classes (lower bound); SUPPORT_ALL_OUT=file.json saves every class of the optimum.
SECTOR=A2g1 (GMAX=g): every 3x3 window admissible, at most one (g) outside A2 (a restriction of the full LP: a
lower bound on it).
usage: [W=4] [SECTOR=A2|A2g1|full] [ROT=1] [SOLVER=ipm|pdlp] [VERIFY=1] python3 p2_wide_thin.py K [K ...]   (run from search/)"""
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables


def cols(x, w, a, b):
    """Columns a .. b-1 of w-wide rows (bit i + w t), as (b-a)-wide rows."""
    n = b - a
    return ((x >> a) & ((1 << n) - 1)) | (((x >> (w + a)) & ((1 << n) - 1)) << n)


def setup(Wd, sector):
    """Valid triples of W-wide rows (bit i + W t), lexsorted int64 array (n, 3): every 3x3 sub-window
    admissible (and in A2 for SECTOR=A2).  Built from 3-wide triples by adding one column at a time
    (join on the last two columns), so W = 5, 6 need no dense table."""
    _, ok, adm = tables()
    good3 = adm.copy()
    ok2 = ok.copy()
    ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
    if os.environ.get('EXTRA'):                    # extra classes allowed with A2 (e.g. a glue class)
        from p2_glue_vocab import canon_table
        extra = [int(c, 16) for c in os.environ['EXTRA'].split(',')]
        ok2 |= np.isin(canon_table(), extra) & adm
    if os.environ.get('CLASSES'):                  # restrict to the listed classes (a lower bound);
        import json                                # with SECTOR=A2g they are the base set instead
        from p2_glue_vocab import canon_table
        incl = np.isin(canon_table(), np.array(json.load(open(os.environ['CLASSES']))))
        if sector.startswith('A2g'):
            ok2 = adm & incl
        else:
            good3 &= incl
    if sector == 'A2':
        good3 &= ok2
    r = np.arange(64)
    A, B, C = np.meshgrid(r, r, r, indexing='ij')
    code = np.zeros(A.shape, dtype=np.int64)
    for jj, R in enumerate((A, B, C)):
        code |= (R & 7) << (3 * jj)
        code |= ((R >> 3) & 7) << (9 + 3 * jj)
    T3 = np.argwhere(good3[code]).astype(np.int64)            # 3-wide rows: bit i + 3 t
    k3 = cols(T3, 3, 0, 2)
    keyL = (k3[:, 0] << 8) | (k3[:, 1] << 4) | k3[:, 2]
    o = np.argsort(keyL, kind='stable')
    keyL, T3s = keyL[o], T3[o]
    T, m = T3, 3
    while m < Wd:
        kr = cols(T, m, m - 2, m)
        keyR = (kr[:, 0] << 8) | (kr[:, 1] << 4) | kr[:, 2]
        lo = np.searchsorted(keyL, keyR, 'left')
        cnt = np.searchsorted(keyL, keyR, 'right') - lo
        idx = np.repeat(lo - np.r_[0, np.cumsum(cnt)[:-1]], cnt) + np.arange(cnt.sum())
        base = np.repeat(T, cnt, axis=0)
        newc = cols(T3s[idx], 3, 2, 3)                          # 1-wide rows: bit t
        nm = m + 1
        out = np.zeros_like(base)
        for t in (0, 1):
            out |= ((base >> (m * t)) & ((1 << m) - 1)) << (nm * t)
            out |= ((newc >> t) & 1) << (m + nm * t)
        T, m = out, nm
    o = np.lexsort((T[:, 2], T[:, 1], T[:, 0]))
    T = T[o]
    if sector.startswith('A2g'):      # fourth column: number of 3x3 windows of the triple outside A2
        glue = np.zeros(len(T), dtype=np.int64)
        for off in range(Wd - 2):
            c3 = np.zeros(len(T), dtype=np.int64)
            for jj in range(3):
                rr = cols(T[:, jj], Wd, off, off + 3)
                c3 |= (rr & 7) << (3 * jj)
                c3 |= ((rr >> 3) & 7) << (9 + 3 * jj)
            glue += ~ok2[c3]
        T = np.column_stack([T, glue])
    return T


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
    """Pack rows (n, k) of `bits` bits into codes (n, L) of uint64 words, L = 1 or 2 (rows never
    straddle a word); compare codes with lexmin / equal, deduplicate with np.unique(axis=0)."""
    per = 64 // bits
    L = -(-rows.shape[1] // per)
    out = np.zeros((len(rows), L), dtype=np.uint64)
    for j in range(rows.shape[1]):
        out[:, j // per] |= rows[:, j].astype(np.uint64) << np.uint64(bits * (j % per))
    return out


def lexmin(a, b):
    """Row-wise lexicographic minimum (most significant word last)."""
    less = np.zeros(len(a), dtype=bool)
    decided = np.zeros(len(a), dtype=bool)
    for c in range(a.shape[1] - 1, -1, -1):
        less |= ~decided & (a[:, c] < b[:, c])
        decided |= a[:, c] != b[:, c]
    return np.where(less[:, None], a, b)


def equal(a, b):
    return (a == b).all(axis=1)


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
        best = p if best is None else lexmin(best, p)
    sign = np.zeros(len(best), dtype=np.int64)
    conflict = np.zeros(len(best), dtype=bool)
    for p, s in imgs:
        hit = equal(p, best)
        conflict |= hit & (sign == -s)
        sign = np.where(hit & (sign == 0), s, sign)
    sign[conflict] = 0
    return best, sign


def words(T, Wd, k, chunk=1 << 21, reps_only=True):
    """Orbit representatives (all words if not reps_only) of the k-row words, extending (k-1)-row
    words in chunks."""
    R = 1 << (2 * Wd)
    key = T[:, 0] * R + T[:, 1]                    # sorted (T is lexsorted)
    dt = np.uint8 if Wd <= 4 else np.uint16
    gmax = int(os.environ.get('GMAX', '1')) if T.shape[1] > 3 else None   # SECTOR=A2g: at most GMAX glue windows
    state = {}

    def extend(x, g=None):
        kk = x[:, -2].astype(np.int64) * R + x[:, -1]
        lo = np.searchsorted(key, kk, 'left')
        hi = np.searchsorted(key, kk, 'right')
        cnt = hi - lo
        idx = np.repeat(lo - np.r_[0, np.cumsum(cnt)[:-1]], cnt) + np.arange(cnt.sum())
        y = np.column_stack([np.repeat(x, cnt, axis=0), T[idx, 2].astype(dt)])
        if gmax is None:
            return y, None
        gy = np.repeat(g, cnt) + T[idx, 3]
        keep = gy <= gmax
        return y[keep], gy[keep]
    w = T[:, :3].astype(dt)
    gw = T[:, 3] if gmax is not None else None
    if gmax is not None:
        w, gw = w[gw <= gmax], gw[gw <= gmax]
    for kk in range(4, k):
        w, gw = extend(w, gw)
    reps, nall = [], 0
    for s0 in range(0, len(w), chunk):
        x = w[s0:s0 + chunk]
        if k > 3:
            x, _ = extend(x, gw[s0:s0 + chunk] if gw is not None else None)
        nall += len(x)
        if not reps_only:
            reps.append(x)
            continue
        code = pack(x, 2 * Wd)
        best = code.copy()
        for g, y in group_images(x, Wd)[1:]:
            best = lexmin(best, pack(y, 2 * Wd))
        reps.append(x[equal(code, best)])
    return np.concatenate(reps), nall


def square_rot_inv(rows, Wd):
    """rot^-1 of W x W squares given as rows (n, W) (cell (i, r, t) = bit i + W t of row r):
    cell (i, r) goes to (r, W-1-i)."""
    out = np.zeros_like(rows)
    for r in range(Wd):
        for i in range(Wd):
            for t in (0, 1):
                out[:, Wd - 1 - i] |= ((rows[:, r] >> (i + Wd * t)) & 1) << (r + Wd * t)
    return out


def square_orbit(rows, Wd):
    best = None
    for g, y in group_images(rows, Wd):
        p = pack(y, 2 * Wd)
        best = p if best is None else lexmin(best, p)
    return best


def build_lp(Wd, k, rot, T, matrix=True):
    """The LP of solve(): words (orbit representatives), objective, constraint matrix and the
    sorted orbit codes of the horizontal keys, vertical keys and rotation orbits (variable order:
    c, h_H[oH], h_V[oV], z[orbs])."""
    x, nall = words(T, Wd, k)
    N = len(x)
    pc = np.array([bin(v).count('1') for v in range(1 << (2 * Wd))])
    if k % 2:
        val = pc[x[:, k // 2]] / (2 * Wd)
    else:
        val = (pc[x[:, k // 2 - 1]] + pc[x[:, k // 2]]) / (4 * Wd)
    lmask = (1 << (Wd - 1)) - 1
    left = (x & lmask) | ((x >> Wd) & lmask) << (Wd - 1)
    right = ((x >> 1) & lmask) | ((x >> (Wd + 1)) & lmask) << (Wd - 1)
    hk = int(os.environ.get('HKEY', k))            # horizontal keys: the centred HKEY rows
    vk = int(os.environ.get('VKEY', k - 1))        # vertical keys: the centred VKEY of the k - 1 rows
    assert (k - hk) % 2 == 0 and (k - 1 - vk) % 2 == 0, "centred sub-keys need matching parity"
    b0, a0 = (k - hk) // 2, (k - 1 - vk) // 2
    cL, sL = canon_keys(left[:, b0:b0 + hk].astype(np.int64), Wd - 1, 0)
    cR, sR = canon_keys(right[:, b0:b0 + hk].astype(np.int64), Wd - 1, 0)
    cT, sT = canon_keys(x[:, 1 + a0:1 + a0 + vk].astype(np.int64), Wd, 2)
    cB, sB = canon_keys(x[:, a0:a0 + vk].astype(np.int64), Wd, 2)
    oH, colH = np.unique(np.concatenate([cL, cR]), axis=0, return_inverse=True)
    oV, colV = np.unique(np.concatenate([cT, cB]), axis=0, return_inverse=True)
    colH, colV = colH.ravel(), colV.ravel()
    nH, nV = len(oH), len(oV)
    r = np.arange(N)
    rows = [r] * 5
    cols = [np.zeros(N, dtype=np.int64), 1 + colH[:N], 1 + colH[N:], 1 + nH + colV[:N], 1 + nH + colV[N:]]
    vals = [-np.ones(N), -sL.astype(float), sR.astype(float), sT.astype(float), -sB.astype(float)]
    nZ = 0
    if rot:
        nsq = k - Wd + 1
        sqrows = np.concatenate([x[:, j:j + Wd] for j in range(nsq)]).astype(np.int64)
        u, inv = np.unique(pack(sqrows, 2 * Wd), axis=0, return_inverse=True)
        inv = inv.ravel()
        first = np.zeros(len(u), dtype=np.int64)
        first[inv] = np.arange(len(inv))
        ur = sqrows[first]                                   # one row-array per distinct square
        o1 = square_orbit(ur, Wd)
        o2 = square_orbit(square_rot_inv(ur, Wd), Wd)
        orbs, oi = np.unique(np.concatenate([o1, o2]), axis=0, return_inverse=True)
        oi = oi.ravel()
        z1, z2 = oi[:len(u)], oi[len(u):]
        nZ = len(orbs)
        for j in range(nsq):
            ii = inv[j * N:(j + 1) * N]
            rows += [r, r]
            cols += [1 + nH + nV + z1[ii], 1 + nH + nV + z2[ii]]
            vals += [np.ones(N), -np.ones(N)]
    if not rot:
        orbs = np.zeros((0, 1), dtype=np.uint64)
    nv = 1 + nH + nV + nZ
    if not matrix:
        return dict(x=x, nall=nall, val=val, oH=oH, oV=oV, orbs=orbs, N=N, nv=nv, nZ=nZ)
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    A.sum_duplicates()
    A.eliminate_zeros()
    return dict(x=x, nall=nall, val=val, A=A, oH=oH, oV=oV, orbs=orbs, N=N, nv=nv, nZ=nZ)


def solve(Wd, k, sector, rot, T):
    t0 = time.time()
    lp = build_lp(Wd, k, rot, T)
    x, nall, val, A, N, nv, nZ = lp['x'], lp['nall'], lp['val'], lp['A'], lp['N'], lp['nv'], lp['nZ']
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
    if os.environ.get('PDLP_TOL'):
        h.setOptionValue("pdlp_d_gap_tol", float(os.environ['PDLP_TOL']))
    if os.environ.get('LOGFILE'):                  # solver progress (iterations, gaps) in a file
        h.setOptionValue("output_flag", True)
        h.setOptionValue("log_to_console", False)
        h.setOptionValue("log_file", os.environ['LOGFILE'])
    t1 = time.time()
    h.passModel(Lp)
    h.run()
    xs = np.array(h.getSolution().col_value)
    v = xs[0]
    if os.environ.get('VERIFY') == '1':
        # every row reads -c + (transfers) <= -val; the certificate (xs[1:]) gives the bound
        # c + max(0, max violation), valid for every word up to rounding
        viol = A @ xs + val
        ub = v + max(0.0, float(viol.max()))
        tight = int((np.abs(viol) < 1e-7).sum())
        print(f"  verified bound of this certificate over all {N} orbit rows: {ub:.9f} "
              f"(max violation {viol.max():.2e}, {tight} rows within 1e-7 of tight)", flush=True)
    if os.environ.get('SUPPORT') and Wd == 3:
        # mass of the optimal pseudo-measure (row duals) on the 3x3 classes outside A2
        from p2_glue_vocab import canon_table
        canon = canon_table()
        _, ok, adm = tables()
        ok2 = ok.copy()
        ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
        if os.environ.get('EXTRA'):                # report the classes outside A2 + EXTRA separately
            extra_set = {int(c, 16) for c in os.environ['EXTRA'].split(',')}
        else:
            extra_set = set()
        mu = np.maximum(-np.array(h.getSolution().row_dual), 0)
        mu /= mu.sum()
        mass, glue_mass = {}, 0.0
        for j in range(k - 2):
            c3 = np.zeros(N, dtype=np.int64)
            for jj in range(3):
                rr = x[:, j + jj].astype(np.int64)
                c3 |= (rr & 7) << (3 * jj)
                c3 |= ((rr >> 3) & 7) << (9 + 3 * jj)
            g = ~ok2[c3] & (mu > 1e-12)
            for cl, m in zip(canon[c3[g]], mu[g]):
                mass[int(cl)] = mass.get(int(cl), 0.0) + m / (k - 2)
        top = sorted(mass.items(), key=lambda t: -t[1])
        newc = {c: m for c, m in mass.items() if c not in extra_set}
        if extra_set:
            print(f"  outside A2 + EXTRA: {len(newc)} classes, frequency {sum(newc.values()):.2e}: "
                  + ", ".join(f"{c:#07x} {m:.2e}" for c, m in sorted(newc.items(), key=lambda t: -t[1])[:10]), flush=True)
        print(f"  glue windows (outside A2) in the optimum: frequency {sum(mass.values()):.6f}, "
              f"{len(top)} classes: " + ", ".join(f"{c:#07x} {m:.2e}" for c, m in top[:20]), flush=True)
        if os.environ.get('SUPPORT_OUT'):
            import json
            json.dump([[c, m] for c, m in top], open(os.environ['SUPPORT_OUT'], 'w'))
        if os.environ.get('SUPPORT_ALL_OUT'):      # every class with mass, for CLASSES= runs
            import json
            allc = set()
            for j in range(k - 2):
                c3 = np.zeros(N, dtype=np.int64)
                for jj in range(3):
                    rr = x[:, j + jj].astype(np.int64)
                    c3 |= (rr & 7) << (3 * jj)
                    c3 |= ((rr >> 3) & 7) << (9 + 3 * jj)
                allc |= set(canon[c3[mu > 1e-9]].tolist())
            json.dump(sorted(int(c) for c in allc), open(os.environ['SUPPORT_ALL_OUT'], 'w'))
            print(f"  support: {len(allc)} classes saved", flush=True)
    if os.environ.get('SAVE'):
        np.save(os.environ['SAVE'], xs)
        np.savez(os.environ['SAVE'].replace('.npy', '_index.npz'), oH=lp['oH'], oV=lp['oV'], orbs=lp['orbs'])
    print(f"{Wd}x{k} {sector}{' + rotation' if rot else ''}: {nall} words, {N} orbit rows, {nv} variables "
          f"({nZ} rotation); value {v:.6f} ({h.modelStatusToString(h.getModelStatus())}; setup {t1 - t0:.0f}s, "
          f"LP {time.time() - t1:.0f}s)", flush=True)
    return v


def main():
    Wd = int(os.environ.get('W', '4'))
    sector = os.environ.get('SECTOR', 'A2')
    rot = os.environ.get('ROT', '1') == '1'
    T = setup(Wd, sector)
    for k in map(int, sys.argv[1:]):
        solve(Wd, k, sector, rot, T)


if __name__ == '__main__':
    main()
