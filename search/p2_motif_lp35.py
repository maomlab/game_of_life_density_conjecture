"""The motif-restricted LP of p2_motif_lp.py on the 3x5 pair window.

2^30 candidate patterns are too many to filter directly, so the 3x5 patterns are built by joining
two restricted 3x4 patterns (rows -2..1 and -1..2) on their common 3x3 block, then filtered by the
partial Life constraints of the 3x5 window.  Every 3x3 sub-window is then allowed or glue of the
motif set M.  The LP tables are indexed by the sub-patterns that actually occur.
usage: python3 p2_motif_lp35.py FAMILY ... | CLASS=0x..,0x..   (run from search/)"""
import json
import os
import sys
import numpy as np
import highspy
import scipy.sparse as sp
from p2avg_lp import setup
from certlib import admissible_patterns, keys
from p2_family_core import PAIR, CACHE
from p2_glue_vocab import canon_table


def restricted(rows, M, ok, canon):
    W, cons, terms = setup(3, rows)
    idx = {tuple(q): k for k, q in enumerate(W)}
    return W, cons, terms, idx


def sub_codes(pats, idx, c):
    sub = np.zeros(len(pats), dtype=np.int64)
    for n, (i, j, t) in enumerate(PAIR):
        sub |= ((pats >> idx[(i, j + c, t)]) & 1) << n
    return sub


def lp(W, terms, P, glue0):
    idx = {tuple(q): k for k, q in enumerate(W)}
    N = len(P)
    val = (((P >> idx[(0, 0, 0)]) & 1) + ((P >> idx[(0, 0, 1)]) & 1)).astype(float) / 2
    r = np.arange(N)
    rows, cols, vals = [r], [np.zeros(N, dtype=np.int64)], [-np.ones(N)]
    nv = 1
    for d, pts in terms:
        k1, k0 = keys(P, W, pts, d), keys(P, W, pts, (0, 0, 0))
        u, inv = np.unique(np.r_[k1, k0], return_inverse=True)
        rows += [r, r]
        cols += [nv + inv[:N], nv + inv[N:]]
        vals += [np.ones(N), -np.ones(N)]
        nv += len(u)
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
    A.sum_duplicates()

    def solve(A, rhs, c0, x0bounds, sense):
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("solver", "ipm")
        h.setOptionValue("run_crossover", "off")
        h.setOptionValue("ipm_optimality_tolerance", 1e-10)
        inf = highspy.kHighsInf
        L = highspy.HighsLp()
        L.num_col_, L.num_row_ = nv, N
        c = np.zeros(nv); c[0] = c0
        lo, hi = np.full(nv, -highspy.kHighsInf), np.full(nv, highspy.kHighsInf)
        lo[0], hi[0] = x0bounds
        L.col_cost_, L.col_lower_, L.col_upper_ = c, lo, hi
        L.sense_ = sense
        L.row_lower_, L.row_upper_ = np.full(N, -inf), rhs
        L.a_matrix_.format_ = highspy.MatrixFormat.kColwise
        L.a_matrix_.start_, L.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
        L.a_matrix_.value_ = A.data
        h.passModel(L)
        h.run()
        return h.getSolution().col_value[0]

    # value(0) = min c with val + A h <= c (column 0 of A is -1)
    v0 = solve(A, -val, 1, (-highspy.kHighsInf, highspy.kHighsInf), highspy.ObjSense.kMinimize)
    print(f"  value(0) = {v0:.6f}", flush=True)
    if v0 > 0.5 + 1e-7:
        return
    # kappa_LP = max mu with val + mu glue0 + A h <= 1/2: one LP, column 0 now carries glue0
    Ak = A.tolil(copy=True)
    Ak[:, 0] = glue0.reshape(-1, 1)
    Ak = Ak.tocsc()
    Ak.eliminate_zeros()
    A_, A = A, Ak
    kap = solve(Ak, 0.5 - val, 1, (0.0, 10.0), highspy.ObjSense.kMaximize)
    A = A_
    print(f"  kappa_LP = {kap:.6f} (1/{1 / kap if kap > 1e-9 else float('inf'):.2f})"
          f"{' (cap: glue cannot occur)' if kap > 9.99 else ''}", flush=True)


def main():
    ok = np.zeros(1 << 18, dtype=bool)
    ok[np.load(CACHE)] = True
    canon = canon_table()
    per = json.load(open('logs/p2_glue_vocab.json'))
    if os.environ.get('CLASS'):
        M = {int(c, 16) for c in os.environ['CLASS'].split(',')}
        name = os.environ['CLASS']
    else:
        M = set()
        for f in sys.argv[1:]:
            M |= set(per[f])
        name = ', '.join(sys.argv[1:])
    Marr = np.array(sorted(M))
    # restricted 3x4 patterns
    W4, cons4, _ = setup(3, 4)
    idx4 = {tuple(q): k for k, q in enumerate(W4)}
    p4 = admissible_patterns(W4, cons4)
    keep = np.ones(len(p4), dtype=bool)
    for c in (-1, 0):
        s = sub_codes(p4, idx4, c)
        keep &= ok[s] | np.isin(canon[s], Marr)
    p4 = p4[keep]
    # join: lower = rows -2..1, upper = rows -1..2 (a 3x4 pattern shifted up by one row)
    W5, cons5, terms5 = setup(3, 5)
    idx5 = {tuple(q): k for k, q in enumerate(W5)}
    lower = np.zeros(len(p4), dtype=np.int64)
    upper = np.zeros(len(p4), dtype=np.int64)
    ovl, ovu = np.zeros(len(p4), dtype=np.int64), np.zeros(len(p4), dtype=np.int64)
    n = 0
    for (i, j, t), k in idx4.items():
        bit = (p4 >> k) & 1
        lower |= bit << idx5[(i, j, t)]
        upper |= bit << idx5[(i, j + 1, t)]
        if j >= -1:                                   # lower's rows -1..1
            ovl |= bit << n_of(i, j, t)
        if j <= 0:                                    # upper's rows -2..0 = rows -1..1 after the shift
            ovu |= bit << n_of(i, j + 1, t)
    ol, ou = np.argsort(ovl, kind='stable'), np.argsort(ovu, kind='stable')
    cand = []
    for key in np.intersect1d(ovl, ovu):
        L_ = lower[ol[np.searchsorted(ovl[ol], key):np.searchsorted(ovl[ol], key, 'right')]]
        U_ = upper[ou[np.searchsorted(ovu[ou], key):np.searchsorted(ovu[ou], key, 'right')]]
        cand.append((L_[:, None] | U_[None, :]).ravel())
    cand = np.unique(np.concatenate(cand))
    P = cand[np.isin(cand, admissible_patterns(W5, cons5, P=cand))]
    glue0 = (~ok[sub_codes(P, idx5, 0)]).astype(float)
    print(f"3x5, motifs of {name}: {len(M)} classes; {len(p4)} restricted 3x4 patterns, "
          f"{len(cand)} joined, {len(P)} admissible 3x5 patterns", flush=True)
    lp(W5, terms5, P, glue0)


def n_of(i, j, t):
    """Bit of cell (i, j, t), j in -1..1, in the overlap code."""
    return (t * 3 + (j + 1)) * 3 + (i + 1)


if __name__ == '__main__':
    main()
