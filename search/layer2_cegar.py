"""Counterexample-guided refinement of the layer-1 rule (ROADMAP track B, defect transport).

`layer2_sat.py` finds locally consistent patches where the positive charge left by the 1x4 rule
(fitted on ground states) cannot be cancelled within radius R.  This loop refits the rule against
them: (1) fit the 1x4 rule (LP: least weighted defect) on the period-2 orbits of tori <= NFIT cells
plus every adversarial patch found so far (each cell of the patch's defined region as a constraint
row, weight ADV); (2) ask layer2_sat for a violating patch with X in an M x M box at radius R; (3)
repeat until none exists (UNSAT: the refined rule survives at this size) or ROUNDS is reached.
The defect counted is: for stators and dead cells the shortfall below the lower bound of the net
outflow, for dead cells and rotors the excess over the upper bound (as in defect_transport).
TORUS=N: the adversary searches real configurations on the N x N torus (layer2_sat torus mode)
instead of patches, whose violators can be fakes.  Patch mode diverged (15 rounds at R = 3, M = 2:
a new violator every round, the weighted defect growing by about 3 per round).
usage (from search/): [ADV=1.0] [TORUS=N] python3 layer2_cegar.py NFIT R M ROUNDS"""
import os
import sys
import time
from collections import Counter
import numpy as np
import scipy.sparse as sp

os.environ.setdefault('CTX', '1x4')
import defect_transport as T     # noqa: E402
import hb_p2_data_rule as D      # noqa: E402
import layer2_sat as L2          # noqa: E402
from pysat.solvers import Cadical153     # noqa: E402

INF = T.INF
ADV = float(os.environ.get('ADV', 1.0))


def data_rows(nfit):
    rows = Counter()
    for A, B in D.configs(nfit):
        add_rows(rows, A, B, 1.0 / A.size)
    return rows


def add_rows(rows, A, B, w, region=None):
    H, V = D.contexts(A, B)
    Hl, Vu = np.roll(H, (0, 1), axis=(0, 1)), np.roll(V, (1, 0), axis=(0, 1))
    ty = T.cell_types(A, B)
    R_, C_ = A.shape
    cells = region if region is not None else [(i, j) for i in range(R_) for j in range(C_)]
    for (i, j) in cells:
        rows[(int(ty[i, j]), int(H[i, j]), int(V[i, j]), int(Hl[i, j]), int(Vu[i, j]))] += w


def fit_rows(rows):
    keyH = sorted({r[1] for r in rows} | {r[3] for r in rows})
    keyV = sorted({r[2] for r in rows} | {r[4] for r in rows})
    hi = {k: i for i, k in enumerate(keyH)}
    vi = {k: len(keyH) + i for i, k in enumerate(keyV)}
    nf = len(keyH) + len(keyV)
    rl = list(rows.items())
    ne = len(rl)
    Rr, Cc, Vv, lo, up = [], [], [], [], []
    r = 0
    for e, ((t, h0, v0, hl, vu), w) in enumerate(rl):
        coef = Counter()
        for j, s in ((hi[h0], 1), (vi[v0], 1), (hi[hl], -1), (vi[vu], -1)):
            coef[j] += s
        terms = [(j, s) for j, s in coef.items() if s]
        tlo, thi = {2: (2, INF), 1: (-2, 0), 0: (0, 0)}[t]
        for j, s in terms:
            Rr.append(r); Cc.append(j); Vv.append(s)
        Rr.append(r); Cc.append(nf + e); Vv.append(1)
        lo.append(tlo); up.append(INF); r += 1
        if thi < INF:
            for j, s in terms:
                Rr.append(r); Cc.append(j); Vv.append(s)
            Rr.append(r); Cc.append(nf + e); Vv.append(-1)
            lo.append(-INF); up.append(thi); r += 1
    A = sp.csr_matrix((Vv, (Rr, Cc)), shape=(r, nf + ne))
    cost = np.concatenate([np.zeros(nf), [w for _, w in rl]])
    st, x, obj = T.solve_lp(cost, A, lo, up, np.concatenate([-np.ones(nf), np.zeros(ne)]),
                            np.concatenate([np.ones(nf), np.full(ne, INF)]))
    rule = {('H', k): x[hi[k]] for k in keyH}
    rule.update({('V', k): x[vi[k]] for k in keyV})
    return rule, obj


def tables_of(rule):
    tab = {}
    for kind in ('H', 'V'):
        for a in range(16):
            for b in range(16):
                code = min(a | (b << 4), b | (a << 4))
                tab[(kind, a, b)] = int(round(rule.get((kind, code), 0.0)))
    return tab


def main(nfit, R, M, rounds):
    rows = data_rows(nfit)
    for rnd in range(rounds):
        t0 = time.time()
        rule, obj = fit_rows(rows)
        frac = max(abs(v - round(v)) for v in rule.values())
        tab = tables_of(rule)
        N = int(os.environ['TORUS']) if os.environ.get('TORUS') else None
        cl, x, X, W = L2.build(R, M, tab, N)
        s = Cadical153(bootstrap_with=cl)
        res = s.solve()
        print(f"round {rnd}: weighted defect {obj:.4f} (largest distance of a flow from an integer: {frac:.3f}); "
              f"R = {R}, M = {M}: {'violating patch' if res else 'NO violating patch'} ({time.time() - t0:.0f}s)", flush=True)
        if not res:
            return
        mdl = set(l for l in s.get_model() if l > 0)
        A = np.array([[int(x[(i, j, 0)] in mdl) for j in range(W)] for i in range(W)], dtype=np.int64)
        B = np.array([[int(x[(i, j, 1)] in mdl) for j in range(W)] for i in range(W)], dtype=np.int64)
        if N:                                  # a real torus configuration: every cell
            add_rows(rows, A, B, ADV)
        else:
            K = R + 3
            lo_, hi_ = K + 1 - R, K + 1 + M + R
            add_rows(rows, A, B, ADV, [(i, j) for i in range(lo_, hi_) for j in range(lo_, hi_)])


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
