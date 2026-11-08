"""Option 2: repair an approximate thin certificate into an exact one at a target value c.

thin_exact.py fixes h_V and z (grid 1/Q) and computes h_H by Bellman-Ford; at the optimum c the
rounding leaves positive cycles.  Each positive cycle C of words is a violated linear inequality
on h_V (h_H telescopes along a cycle):
    sum_{w in C} [ val(w) - c + sT h_V(T_w) - sB h_V(B_w) + F_z(w) ] <= 0.
Loop: Bellman-Ford with early cycle detection (the predecessor graph is checked every CHECK
passes, all its disjoint cycles are collected); the cycles found so far become constraints of a
small LP (minimum L1 change of h_V, with a margin for rounding to the grid); the rounded change is
checked exactly; repeat until Bellman-Ford converges (an exact certificate of value c) or ROUNDS.
Per-word data are cached in CACHE (keys, signs, base weights), so a round costs only the passes.
usage: [W=3] [ROT=1] [Q=2^24] [CACHE=dir] [ROUNDS=50] python3 thin_repair.py K CERT.npy C   (from search/)"""
import os
import sys
import time
from fractions import Fraction
import numpy as np
import numba
import scipy.sparse as sp
import highspy
from p2_wide_thin import setup, build_lp, words, canon_keys, pack, square_orbit, square_rot_inv

CHECK = int(os.environ.get('CHECK', '16'))


@numba.njit(cache=True)
def bf_block(src, dst, w, g, pred, passes):
    changed = 0
    for p in range(passes):
        changed = 0
        for e in range(src.shape[0]):
            v = g[src[e]] + w[e]
            if v > g[dst[e]]:
                g[dst[e]] = v
                pred[dst[e]] = e
                changed += 1
        if changed == 0:
            return 0
    return changed


@numba.njit(cache=True)
def pred_cycles(pred, src, n):
    """Disjoint cycles of the predecessor graph (node v <- src[pred[v]]): a flat edge array and
    the offsets of the cycles in it."""
    state = np.zeros(n, dtype=np.int8)          # 0 new, 1 on the current path, 2 done
    edges = np.empty(n, dtype=np.int64)
    offs = np.zeros(n + 1, dtype=np.int64)
    ne, nc = 0, 0
    for s in range(n):
        if state[s] != 0:
            continue
        v = s
        while v >= 0 and state[v] == 0:
            state[v] = 1
            e = pred[v]
            v = src[e] if e >= 0 else -1
        if v >= 0 and state[v] == 1:            # closed a cycle on the current path
            u = v
            while True:
                e = pred[u]
                edges[ne] = e
                ne += 1
                u = src[e]
                if u == v:
                    break
            nc += 1
            offs[nc] = ne
        v = s
        while v >= 0 and state[v] == 1:
            state[v] = 2
            e = pred[v]
            v = src[e] if e >= 0 else -1
    return edges[:ne], offs[:nc + 1]


def build_cache(Wd, k, rot, cert, Q, cache):
    T = setup(Wd, 'A2')
    lp = build_lp(Wd, k, rot, T, matrix=False)
    oH, oV = lp['oH'][:, 0], lp['oV'][:, 0]
    orbs = lp['orbs'][:, 0] if rot else None
    nH, nV = len(oH), len(oV)
    xs = np.load(cert)
    assert len(xs) == lp['nv']
    del lp
    hH = xs[1:1 + nH]
    Z = np.round(xs[1 + nH + nV:] * Q).astype(np.int64) if rot else None
    allw, _ = words(T, Wd, k, reps_only=False)
    N = len(allw)
    pc = np.array([bin(v).count('1') for v in range(1 << (2 * Wd))])
    lmask = (1 << (Wd - 1)) - 1
    Lc = np.empty(N, dtype=np.uint64); Rc = np.empty(N, dtype=np.uint64)
    it = np.empty(N, dtype=np.int32); ib = np.empty(N, dtype=np.int32)
    sT = np.empty(N, dtype=np.int8); sB = np.empty(N, dtype=np.int8)
    base = np.empty(N, dtype=np.int64)               # S * val + (2W) * F_z, in units 1/S
    g0L = np.empty(N); g0R = np.empty(N)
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
        it[a:a + CH] = np.searchsorted(oV, ct[:, 0]); ib[a:a + CH] = np.searchsorted(oV, cb[:, 0])
        sT[a:a + CH] = st; sB[a:a + CH] = sb
        f = np.zeros(len(x), dtype=np.int64)
        if rot:
            for j in range(k - Wd + 1):
                sq = x[:, j:j + Wd].astype(np.int64)
                f += Z[np.searchsorted(orbs, square_orbit(sq, Wd)[:, 0])]
                f -= Z[np.searchsorted(orbs, square_orbit(square_rot_inv(sq, Wd), Wd)[:, 0])]
        base[a:a + CH] = v + (2 * Wd) * f
    del allw
    keys, inv = np.unique(np.concatenate([Lc, Rc]), return_inverse=True)
    Li, Ri = inv[:N].astype(np.int32), inv[N:].astype(np.int32)
    g0 = np.full(len(keys), -np.inf)
    np.maximum.at(g0, Li, g0L); np.maximum.at(g0, Ri, g0R)
    HV = np.round(xs[1 + nH:1 + nH + nV] * Q).astype(np.int64)
    os.makedirs(cache, exist_ok=True)
    for name, arr in dict(Li=Li, Ri=Ri, it=it, ib=ib, sT=sT, sB=sB, base=base, g0=g0, HV=HV).items():
        np.save(f'{cache}/{name}.npy', arr)


def main():
    Wd = int(os.environ.get('W', '3'))
    rot = os.environ.get('ROT', '1') == '1'
    Q = int(os.environ.get('Q', str(1 << 24)))
    rounds = int(os.environ.get('ROUNDS', '50'))
    k, cert, c = int(sys.argv[1]), sys.argv[2], Fraction(sys.argv[3])
    cache = os.environ.get('CACHE', f'logs/impossibility/repair_cache_{Wd}x{k}')
    S = 2 * Wd * Q
    t0 = time.time()
    if not os.path.exists(f'{cache}/HV.npy'):
        build_cache(Wd, k, rot, cert, Q, cache)
        print(f"cache built in {cache} ({time.time() - t0:.0f}s)", flush=True)
    L = {n: np.load(f'{cache}/{n}.npy') for n in ('Li', 'Ri', 'it', 'ib', 'sT', 'sB', 'base', 'g0', 'HV')}
    Li, Ri, it, ib = L['Li'], L['Ri'], L['it'], L['ib']
    sT, sB, base, HV = L['sT'].astype(np.int64), L['sB'].astype(np.int64), L['base'], L['HV'].copy()
    num = -((-c.numerator * S) // c.denominator)
    c = Fraction(num, S)
    n = len(L['g0'])
    g = np.floor(L['g0'] * S).astype(np.int64)
    cons = []                                          # (dict orbit -> coefficient, constant)
    src64, dst64 = Ri.astype(np.int64), Li.astype(np.int64)
    print(f"{Wd}x{k}: {len(Li)} words, {n} keys, {len(HV)} vertical orbits; target c = {c} ({float(c):.9f})", flush=True)
    for rnd in range(rounds):
        w = base - num + (2 * Wd) * (sT * HV[it] - sB * HV[ib])
        pred = np.full(n, -1, dtype=np.int64)
        t1 = time.time()
        cycles, passes = [], 0
        while True:
            ch = bf_block(src64, dst64, w, g, pred, CHECK)
            passes += CHECK
            if ch == 0:
                break
            fe, offs = pred_cycles(pred, src64, n)
            cycles = [fe[offs[i]:offs[i + 1]] for i in range(len(offs) - 1)]
            cycles = [cy for cy in cycles if w[cy].sum() > 0][:2000]
            if cycles:
                break
        if not cycles:
            print(f"round {rnd}: Bellman-Ford converged after {passes} passes: EXACT CERTIFICATE of value {c} "
                  f"(h_V, z on 1/{Q}, h_H on 1/{S}) ({time.time() - t1:.0f}s)", flush=True)
            np.save(f'{cache}/HV_exact.npy', HV)
            np.save(f'{cache}/hH_exact.npy', g)
            return
        exc = [int(w[cy].sum()) for cy in cycles]
        for cy in cycles:
            coef = {}
            for e in cy:
                coef[int(it[e])] = coef.get(int(it[e]), 0) + 2 * Wd * int(sT[e])
                coef[int(ib[e])] = coef.get(int(ib[e]), 0) - 2 * Wd * int(sB[e])
            coef = {o: a for o, a in coef.items() if a}
            const = int((base[cy] - num).sum())
            cons.append((coef, const))
        # minimum L1 change of h_V satisfying every collected cycle constraint with a margin
        var = sorted({o for cf, _ in cons for o in cf})
        idx = {o: j for j, o in enumerate(var)}
        nvar = len(var)
        rows, cols, vals, ub = [], [], [], []
        for r, (cf, const) in enumerate(cons):
            for o, a in cf.items():
                rows.append(r); cols.append(idx[o]); vals.append(a)
            margin = sum(abs(a) for a in cf.values())          # absorbs rounding of each change
            ub.append(-const - sum(a * HV[o] for o, a in cf.items()) - margin)
        A = sp.csr_matrix((vals, (rows, cols)), shape=(len(cons), nvar))
        Afull = sp.hstack([A, -A]).tocsc()                      # change = d+ - d-
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = 2 * nvar, len(cons)
        lp.col_cost_ = np.ones(2 * nvar)
        lp.col_lower_, lp.col_upper_ = np.zeros(2 * nvar), np.full(2 * nvar, highspy.kHighsInf)
        lp.row_lower_, lp.row_upper_ = np.full(len(cons), -highspy.kHighsInf), np.array(ub, dtype=float)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_, lp.a_matrix_.index_ = Afull.indptr, Afull.indices
        lp.a_matrix_.value_ = Afull.data.astype(float)
        h.passModel(lp)
        h.run()
        if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            print(f"round {rnd}: repair LP {h.modelStatusToString(h.getModelStatus())}: the collected cycles cannot "
                  f"all be satisfied at c = {c}", flush=True)
            return
        d = np.array(h.getSolution().col_value)
        delta = np.round(d[:nvar] - d[nvar:]).astype(np.int64)
        HV[np.array(var)] += delta
        bad = sum(1 for cf, const in cons if const + sum(a * HV[o] for o, a in cf.items()) > 0)
        print(f"round {rnd}: {passes} passes, {len(cycles)} positive cycles (excess max {max(exc)}/{S}, "
              f"total {sum(exc)}), {len(cons)} constraints on {nvar} orbits; change |d|_1 = {np.abs(delta).sum()}/{Q}; "
              f"violated after rounding: {bad} ({time.time() - t1:.0f}s)", flush=True)
    print(f"no exact certificate after {rounds} rounds", flush=True)


if __name__ == '__main__':
    main()
