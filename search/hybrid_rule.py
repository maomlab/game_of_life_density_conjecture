"""A hybrid layer 1 for HB in period 2: still-life rule away from rotors, fitted corrections near them.

Edge flow (half-units): the proved still-life value (`rotor_zone.still_flows` on the stator set) if
the edge's 3 x 4 block contains no rotor; otherwise a value c(k) in [-1, 1] depending on the 1 x 4
pair context k of the edge (as in defect_transport, identified under the exchange of generations).
The c(k) are fitted by LP (least average shortfall of the HB lower bounds: net >= 2, -2, 0 at
stators, dead cells, rotors) on the period-2 orbits of tori <= NFIT cells; then the charge and the
least-cost repairs are measured on all density-1/2 configurations of tori <= NTEST cells and the
12 kinds.  usage (from search/): python3 hybrid_rule.py NFIT NTEST"""
import os
import sys
import time
from collections import Counter
import numpy as np
import scipy.sparse as sp

os.environ['CTX'] = '1x4'
import defect_transport as T     # noqa: E402
import hb_p2_data_rule as D      # noqa: E402
import rotor_zone as RZ          # noqa: E402

INF = T.INF
OFF34 = [(dr, dc) for dr in (-1, 0, 1) for dc in (-1, 0, 1, 2)]


def block_has_rotor(Rm):
    hH = np.zeros(Rm.shape, dtype=bool); hV = np.zeros(Rm.shape, dtype=bool)
    for dr, dc in OFF34:
        hH |= np.roll(Rm, (-dr, -dc), axis=(0, 1))
        hV |= np.roll(Rm, (-dc, -dr), axis=(0, 1))
    return hH, hV


def parts(A, B):
    """Per edge: fixed still-life value or a 1x4 context index (for the fitted correction)."""
    S = A & B; Dd = (1 - A) & (1 - B); Rm = (S + Dd) == 0
    sH, sV = RZ.still_flows(S)
    rH, rV = block_has_rotor(Rm)
    cH, cV = D.contexts(A, B)
    return sH, sV, rH, rV, cH, cV, T.cell_types(A, B)


def fit(nfit):
    t0 = time.time()
    rows = Counter()
    for A, B in D.configs(nfit):
        A, B = A.astype(np.int64), B.astype(np.int64)
        sH, sV, rH, rV, cH, cV, ty = parts(A, B)
        w = 1.0 / A.size
        R_, C_ = A.shape
        for i in range(R_):
            for j in range(C_):
                terms, const = [], 0
                for (ii, jj, kind, sign) in ((i, j, 'H', 1), (i, j, 'V', 1), (i, (j - 1) % C_, 'H', -1), ((i - 1) % R_, j, 'V', -1)):
                    rot = rH[ii, jj] if kind == 'H' else rV[ii, jj]
                    if rot:
                        terms.append(((kind, int((cH if kind == 'H' else cV)[ii, jj])), sign))
                    else:
                        const += sign * int((sH if kind == 'H' else sV)[ii, jj])
                rows[(int(ty[i, j]), const, tuple(sorted(terms)))] += w
    keys = sorted({k for (_, _, terms) in rows for k, _ in terms})
    ki = {k: n for n, k in enumerate(keys)}
    nf = len(keys)
    rl = list(rows.items())
    Rr, Cc, Vv, lo = [], [], [], []
    for e, ((t, const, terms), w) in enumerate(rl):
        coef = Counter()
        for k, s in terms:
            coef[ki[k]] += s
        for j, s in coef.items():
            if s:
                Rr.append(e); Cc.append(j); Vv.append(s)
        Rr.append(e); Cc.append(nf + e); Vv.append(1)
        lo.append({2: 2, 1: -2, 0: 0}[t] - const)          # net + slack >= need
    A = sp.csr_matrix((Vv, (Rr, Cc)), shape=(len(rl), nf + len(rl)))
    cost = np.concatenate([np.zeros(nf), [w for _, w in rl]])
    st, x, obj = T.solve_lp(cost, A, lo, np.full(len(rl), INF), np.concatenate([-np.ones(nf), np.zeros(len(rl))]),
                            np.concatenate([np.ones(nf), np.full(len(rl), INF)]))
    nconf = sum(w for _, w in rl)
    corr = {k: x[ki[k]] for k in keys}
    vals = Counter(round(v, 3) for v in corr.values())
    print(f"fit on tori <= {nfit}: {len(rl)} cell patterns, {nf} rotor contexts; {st}; average shortfall "
          f"{obj / nconf:.4f} half-units per cell; correction values {sorted(vals.items())[:8]} ({time.time() - t0:.0f}s)", flush=True)
    return corr


def flows(A, B, corr):
    sH, sV, rH, rV, cH, cV, ty = parts(A, B)
    fH = np.where(rH, np.vectorize(lambda k: corr.get(('H', int(k)), 0.0))(cH), sH)
    fV = np.where(rV, np.vectorize(lambda k: corr.get(('V', int(k)), 0.0))(cV), sV)
    return fH, fV


def main(nfit, ntest):
    corr = fit(nfit)
    longest, n, charge = Counter(), 0, []
    for A, B in D.configs(ntest, half_only=True):
        A, B = A.astype(np.int64), B.astype(np.int64)
        fH, fV = flows(A, B, corr)
        st, defect, cost, mass, lg = RZ.repair_with(A, B, fH, fV)
        longest[lg] += 1; n += 1; charge.append(defect / A.size)
    print(f"{n} density-1/2 configurations: charge per cell mean {np.mean(charge):.4f}, max {np.max(charge):.4f}; "
          f"longest repair path (bound): {sorted(longest.items())}", flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
