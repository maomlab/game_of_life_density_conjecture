"""A vertically periodic period-2 configuration of density exactly 1/2 that carries glue, if one
exists among the cyclic 3 x p words (p2_vperiod.py), checked by direct simulation.

LP over circulations x on the word graph: sum x = 1, mean density >= 1/2, maximize the glue
frequency (simplex, so x is a vertex: one cycle).  The cycle is unrolled into a torus of p rows
and P columns (phase 0 and phase 1), Life is applied on the torus, and the density and the glue
windows (3x3 pair windows outside the allowed set) are counted from the grids alone.
usage: [CLASS=0x..,..] python3 p2_vperiod_witness.py P   (run from search/; writes
       logs/vperiod_witness_P.json)"""
import json
import os
import sys
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables, PAIR
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, two
from p2_vperiod import cyclic_words


def life(X):
    n = sum(np.roll(np.roll(X, a, 0), b, 1) for a in (-1, 0, 1) for b in (-1, 0, 1)) - X
    return ((n == 3) | ((X == 1) & (n == 2))).astype(np.uint8)


def main():
    p = int(sys.argv[1])
    W3, ok, adm = tables()
    canon = canon_table()
    code = row_codes()
    if os.environ.get('CLASS'):
        M = np.array(sorted(int(c, 16) for c in os.environ['CLASS'].split(',')))
        good = adm[code] & (ok[code] | np.isin(canon[code], M))
    else:
        good = adm[code]
    glue3 = adm[code] & ~ok[code]
    w = cyclic_words(good, p)
    N = len(w)
    val = 0.5 * (((w >> 1) & 1) + ((w >> 4) & 1)).sum(axis=1) / p
    g = sum(glue3[w[:, (j - 1) % p], w[:, j], w[:, (j + 1) % p]] for j in range(p)).astype(float) / p
    Lk = np.zeros(N, dtype=np.int64); Rk = np.zeros(N, dtype=np.int64)
    for j in range(p):
        Lk |= two(w[:, j], 0) << (4 * j)
        Rk |= two(w[:, j], 1) << (4 * j)
    uk, inv = np.unique(np.r_[Lk, Rk], return_inverse=True)
    n = len(uk)
    e = np.arange(N)
    # rows: node balance (n), sum x = 1, density >= 1/2
    A = sp.csc_matrix((np.r_[-np.ones(N), np.ones(N), np.ones(N), val - 0.5],
                       (np.r_[inv[:N], inv[N:], np.full(N, n), np.full(N, n + 1)], np.r_[e, e, e, e])),
                      shape=(n + 2, N))
    A.sum_duplicates()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "simplex")
    inf = highspy.kHighsInf
    Lp = highspy.HighsLp()
    Lp.num_col_, Lp.num_row_ = N, n + 2
    Lp.sense_ = highspy.ObjSense.kMaximize
    Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = g, np.zeros(N), np.full(N, inf)
    Lp.row_lower_ = np.r_[np.zeros(n), 1.0, 0.0]
    Lp.row_upper_ = np.r_[np.zeros(n), 1.0, inf]
    Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    Lp.a_matrix_.value_ = A.data
    h.passModel(Lp)
    h.run()
    x = np.array(h.getSolution().col_value)
    phi = float(x @ g)
    print(f"vertical period {p}: {N} words; max glue frequency at density >= 1/2: {phi:.6f}", flush=True)
    if phi < 1e-9:
        return
    S = np.flatnonzero(x > 1e-9)
    # follow one cycle through the support
    byL = {}
    for s in S:
        byL.setdefault(int(Lk[s]), []).append(s)
    cyc, seen, cur = [], {}, S[np.argmax(g[S])]
    while cur not in seen:
        seen[cur] = len(cyc); cyc.append(cur)
        cur = byL[int(Rk[cur])][0]
    cyc = cyc[seen[cur]:]
    P = len(cyc)
    cols = np.array([[(w[s, j] >> 1) & 1 for j in range(p)] for s in cyc])          # phase 0 middle column
    cols1 = np.array([[(w[s, j] >> 4) & 1 for j in range(p)] for s in cyc])
    X, Y = cols.T.astype(np.uint8), cols1.T.astype(np.uint8)                       # p rows x P columns
    okF, okB = np.array_equal(life(X), Y), np.array_equal(life(Y), X)
    # glue windows from the grids alone
    nglue, classes = 0, set()
    for r in range(p):
        for c in range(P):
            cd = 0
            for nbit, (i, j, t) in enumerate(PAIR):
                G = X if t == 0 else Y
                cd |= int(G[(r + j) % p, (c + i) % P]) << nbit
            if not ok[cd]:
                nglue += 1
                classes.add(int(canon[cd]))
    dens = (X.sum() + Y.sum()) / (2 * p * P)
    print(f"cycle of {P} columns: Life(X) = Y {okF}, Life(Y) = X {okB}; density {X.sum() + Y.sum()}/{2 * p * P} "
          f"= {dens:.6f}; glue windows {nglue} of {p * P}; classes {sorted(hex(c) for c in classes)}", flush=True)
    for name, G in (('phase 0', X), ('phase 1', Y)):
        print(name)
        for row in reversed(range(p)):
            print('  ' + ''.join('#' if v else '.' for v in G[row]))
    json.dump({'p': p, 'P': P, 'X': X.tolist(), 'Y': Y.tolist(), 'glue': nglue,
               'classes': sorted(classes)}, open(f'logs/vperiod_witness_{p}.json', 'w'))


if __name__ == '__main__':
    main()
