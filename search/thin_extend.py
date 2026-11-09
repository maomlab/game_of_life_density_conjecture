"""Option 1 (glue under coupling): extend a certificate of the coupled A2 thin LP to A2 + extra classes.

The A2 certificate (h_V, z on its keys and orbits; its key index from p2_wide_thin.py SAVE=...) is
kept, rounded to the grid 1/Q.  The words of the larger sector (EXTRA classes allowed) bring new
vertical keys (containing an extra window) and new rotation orbits: these get free integer
variables, starting at 0.  At the target c, Bellman-Ford computes h_H exactly on the horizontal key
graph of all words; a positive cycle gives a linear cut on the new variables only (the old ones are
fixed), and the cycles of genuine density-1/2 configurations never contain an extra window, so the
cuts can take a rounding margin.  Rounds alternate Bellman-Ford and a minimum-L1 LP on the cuts.
Success: an exact rational certificate of value c for the larger sector (h_V, z on 1/Q, h_H on 1/S).
usage: EXTRA=0x..,.. [Q=2^30] [ROUNDS=60] python3 thin_extend.py K CERT.npy CERT_index.npz C   (from search/)"""
import os
import sys
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import highspy
from p2_wide_thin import setup, words, canon_keys, pack, square_orbit, square_rot_inv
from thin_repair import bf_block, pred_cycles

CHECK = int(os.environ.get('CHECK', '16'))


def main():
    Wd = 3
    Q = int(os.environ.get('Q', str(1 << 30)))
    rounds = int(os.environ.get('ROUNDS', '60'))
    k, cert, index, c = int(sys.argv[1]), sys.argv[2], sys.argv[3], Fraction(sys.argv[4])
    S = 2 * Wd * Q
    num = -((-c.numerator * S) // c.denominator)
    c = Fraction(num, S)
    t0 = time.time()
    ix = np.load(index)
    oH, oV, orbs = ix['oH'][:, 0], ix['oV'][:, 0], ix['orbs'][:, 0]
    nH, nV, nZ = len(oH), len(oV), len(orbs)
    xs = np.load(cert)
    assert len(xs) == 1 + nH + nV + nZ
    hH = xs[1:1 + nH]
    HVold = np.round(xs[1 + nH:1 + nH + nV] * Q).astype(np.int64)
    Zold = np.round(xs[1 + nH + nV:] * Q).astype(np.int64)
    T = setup(Wd, 'A2')                                  # EXTRA in the environment enlarges A2
    allw, N = words(T, Wd, k, reps_only=False)
    pc = np.array([bin(v).count('1') for v in range(64)])
    lmask = 3
    Lc = np.empty(N, dtype=np.uint64); Rc = np.empty(N, dtype=np.uint64)
    ct_all = np.empty(N, dtype=np.uint64); cb_all = np.empty(N, dtype=np.uint64)
    sT = np.empty(N, dtype=np.int8); sB = np.empty(N, dtype=np.int8)
    v0 = np.empty(N, dtype=np.int64)
    # rotation orbits of every row triple (index r0 + 64 r1 + 4096 r2): the old z value, or a new orbit
    tri = np.arange(1 << 18)
    rows3 = np.stack([tri % 64, tri // 64 % 64, tri // 4096], axis=1).astype(np.int64)
    oP = square_orbit(rows3, Wd)[:, 0]
    oM = square_orbit(square_rot_inv(rows3, Wd), Wd)[:, 0]
    allowed3 = np.zeros(1 << 18, dtype=bool)
    allowed3[T[:, 0] + 64 * T[:, 1] + 4096 * T[:, 2]] = True
    newcodes = np.unique(np.concatenate([oP[allowed3], oM[allowed3]]))
    newcodes = newcodes[~np.isin(newcodes, orbs)]
    def zval(o):
        p = np.minimum(np.searchsorted(orbs, o), nZ - 1)
        return np.where(orbs[p] == o, Zold[p], 0)
    def nid(o):
        p = np.minimum(np.searchsorted(newcodes, o), max(len(newcodes) - 1, 0))
        return np.where((len(newcodes) > 0) & (newcodes[p] == o), p, -1) if len(newcodes) else np.full(len(o), -1)
    zP, zM, nP, nM = zval(oP), zval(oM), nid(oP), nid(oM)
    fz0 = np.zeros(N, dtype=np.int64)                  # rotation term of the old orbits
    sp_w, sp_o, sp_s = [], [], []                      # new orbits: (word, orbit, +-1)
    g0L = np.zeros(N); g0R = np.zeros(N)
    CH = 1 << 22
    for a in range(0, N, CH):
        x = allw[a:a + CH]
        v0[a:a + CH] = pc[x[:, k // 2]] * Q if k % 2 else (pc[x[:, k // 2 - 1]] + pc[x[:, k // 2]]) * Q // 2
        left = ((x & lmask) | ((x >> 3) & lmask) << 2).astype(np.int64)
        right = (((x >> 1) & lmask) | ((x >> 4) & lmask) << 2).astype(np.int64)
        Lc[a:a + CH] = pack(left, 4)[:, 0]
        Rc[a:a + CH] = pack(right, 4)[:, 0]
        cl, sl = canon_keys(left, 2, 0)
        cr, sr = canon_keys(right, 2, 0)
        il, ir = np.searchsorted(oH, cl[:, 0]), np.searchsorted(oH, cr[:, 0])
        il, ir = np.minimum(il, nH - 1), np.minimum(ir, nH - 1)
        g0L[a:a + CH] = np.where(oH[il] == cl[:, 0], sl * hH[il], 0.0)   # warm start on old keys
        g0R[a:a + CH] = np.where(oH[ir] == cr[:, 0], sr * hH[ir], 0.0)
        ct, st = canon_keys(x[:, 1:].astype(np.int64), Wd, 2)
        cb, sb = canon_keys(x[:, :-1].astype(np.int64), Wd, 2)
        ct_all[a:a + CH], cb_all[a:a + CH] = ct[:, 0], cb[:, 0]
        sT[a:a + CH], sB[a:a + CH] = st, sb
        for j in range(k - 2):
            t3 = x[:, j].astype(np.int64) + 64 * x[:, j + 1].astype(np.int64) + 4096 * x[:, j + 2].astype(np.int64)
            fz0[a:a + CH] += zP[t3] - zM[t3]
            for nn, sg in ((nP[t3], 1), (nM[t3], -1)):
                hit = np.flatnonzero(nn >= 0)
                sp_w.append(a + hit); sp_o.append(nn[hit]); sp_s.append(np.full(len(hit), sg))
    del allw
    sp_w, sp_o, sp_s = np.concatenate(sp_w), np.concatenate(sp_o), np.concatenate(sp_s)
    nZnew = len(newcodes)
    Zn = np.zeros(nZnew, dtype=np.int64)
    # per-word new-orbit terms as a sparse matrix (word x new orbit)
    Wz = sp.csr_matrix((sp_s.astype(np.int64), (sp_w, sp_o)), shape=(N, max(nZnew, 1)))
    # vertical keys: old index if present in the A2 certificate, else a new variable
    keysV, invV = np.unique(np.concatenate([ct_all, cb_all]), return_inverse=True)
    pos = np.minimum(np.searchsorted(oV, keysV), nV - 1)
    oldV = oV[pos] == keysV
    HV = np.zeros(len(keysV), dtype=np.int64)
    HV[oldV] = HVold[pos[oldV]]
    it, ib = invV[:N].astype(np.int64), invV[N:].astype(np.int64)
    del invV, ct_all, cb_all
    keys, inv = np.unique(np.concatenate([Lc, Rc]), return_inverse=True)
    n = len(keys)
    src, dst = inv[N:].astype(np.int64), inv[:N].astype(np.int64)   # edge R -> L
    del inv, Lc, Rc
    g0 = np.full(n, -np.inf)
    np.maximum.at(g0, dst, g0L); np.maximum.at(g0, src, g0R)
    g0[~np.isfinite(g0)] = 0.0
    g = np.floor(g0 * S).astype(np.int64)
    del g0L, g0R, g0
    newV = np.flatnonzero(~oldV)
    print(f"{Wd}x{k} + EXTRA: {N} words, {n} horizontal keys; vertical keys {len(keysV)} ({len(newV)} new), "
          f"new rotation orbits {nZnew}; target c = {c} ({float(c):.9f}) ({time.time() - t0:.0f}s)", flush=True)
    vid = -np.ones(len(keysV), dtype=np.int64); vid[newV] = np.arange(len(newV))
    sT64, sB64 = sT.astype(np.int64), sB.astype(np.int64)
    cons = []
    for rnd in range(rounds):
        fz = fz0 + (Wz @ Zn if nZnew else 0)
        w = v0 - num + 6 * (sT64 * HV[it] - sB64 * HV[ib] + fz)
        pred = np.full(n, -1, dtype=np.int64)
        t1 = time.time()
        cycles, passes = [], 0
        while True:
            ch = bf_block(src, dst, w, g, pred, CHECK)
            passes += CHECK
            if ch == 0:
                break
            fe, offs = pred_cycles(pred, src, n)
            cycles = [fe[offs[i]:offs[i + 1]] for i in range(len(offs) - 1)]
            cycles = [cy for cy in cycles if w[cy].sum() > 0][:2000]
            if cycles:
                break
        if not cycles:
            print(f"round {rnd}: Bellman-Ford converged after {passes} passes: EXACT CERTIFICATE of value {c} for "
                  f"A2 + EXTRA ({time.time() - t1:.0f}s)", flush=True)
            return
        fixable = 0
        for cy in cycles:
            coef = {}
            for e in cy:
                for kk, sgn in ((it[e], 6 * int(sT[e])), (ib[e], -6 * int(sB[e]))):
                    if vid[kk] >= 0:
                        coef[int(vid[kk])] = coef.get(int(vid[kk]), 0) + sgn
                row = Wz.getrow(int(e)) if nZnew else None
                if row is not None:
                    for col, val in zip(row.indices, row.data):
                        key = len(newV) + int(col)
                        coef[key] = coef.get(key, 0) + 6 * int(val)
            coef = {o: a for o, a in coef.items() if a}
            if not coef:
                continue                       # a cycle of old words only: not repairable here
            fixable += 1
            cons.append((coef, int(w[cy].sum()), [int(e) for e in cy]))
        if not fixable:
            print(f"round {rnd}: {len(cycles)} positive cycles, none through a new variable: the A2 part itself "
                  f"fails at c (raise c)", flush=True)
            return
        var = sorted({o for cf, _, _ in cons for o in cf})
        idx = {o: j for j, o in enumerate(var)}
        rows, cols, vals, ub = [], [], [], []
        for r, (cf, _, cy) in enumerate(cons):
            exc = int(w[cy].sum())
            for o, a in cf.items():
                rows.append(r); cols.append(idx[o]); vals.append(a)
            ub.append(-exc - sum(abs(a) for a in cf.values()))      # current excess, rounding margin
        A = sp.csr_matrix((vals, (rows, cols)), shape=(len(cons), len(var)))
        Af = sp.hstack([A, -A]).tocsc()
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        lp = highspy.HighsLp()
        nvar = len(var)
        lp.num_col_, lp.num_row_ = 2 * nvar, len(cons)
        lp.col_cost_ = np.ones(2 * nvar)
        lp.col_lower_, lp.col_upper_ = np.zeros(2 * nvar), np.full(2 * nvar, highspy.kHighsInf)
        lp.row_lower_, lp.row_upper_ = np.full(len(cons), -highspy.kHighsInf), np.array(ub, dtype=float)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_, lp.a_matrix_.index_ = Af.indptr, Af.indices
        lp.a_matrix_.value_ = Af.data.astype(float)
        h.passModel(lp)
        h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            print(f"round {rnd}: cut LP {h.modelStatusToString(h.getModelStatus())} with {len(cons)} cuts: the extra "
                  f"windows cannot be priced at c = {c} by these cycles", flush=True)
            return
        d = np.array(h.getSolution().col_value)
        delta = np.round(d[:nvar] - d[nvar:]).astype(np.int64)
        for o, dv in zip(var, delta):
            if o < len(newV):
                HV[newV[o]] += dv
            else:
                Zn[o - len(newV)] += dv
        print(f"round {rnd}: {passes} passes, {len(cycles)} positive cycles ({fixable} through new variables), "
              f"{len(cons)} cuts on {nvar} variables, |change|_1 = {np.abs(delta).sum()} ({time.time() - t1:.0f}s)", flush=True)
    print(f"no certificate after {rounds} rounds", flush=True)


if __name__ == '__main__':
    main()
