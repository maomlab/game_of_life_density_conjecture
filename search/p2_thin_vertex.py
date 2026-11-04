"""An extreme optimal pseudo-measure of a restricted 3 x k thin LP.

Solves the thin LP restricted to the allowed windows plus the CLASS motifs (interior point with
crossover, so the solution is a vertex) and writes the support of the optimal measure (row duals):
the words (k rows, 6-bit codes), their masses, density and glue windows, to
logs/thin_vertex_3K_TAG.json.  Prints the mass denominators and how the support splits into
vertical cycles (a word's successors are the support words whose bottom k-1 rows are its top
k-1 rows).
usage: K=7 TAG=S5 CLASS=0x..,0x.. python3 p2_thin_vertex.py   (run from search/)"""
import json
import os
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import highspy
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, words_of, lp_keys


def main():
    k = int(os.environ.get('K', '7'))
    tag = os.environ.get('TAG', 'x')
    M = np.array(sorted(int(c, 16) for c in os.environ['CLASS'].split(',')))
    W3, ok, adm = tables()
    canon = canon_table()
    code = row_codes()
    good = adm[code] & (ok[code] | np.isin(canon[code], M))
    glue3 = adm[code] & ~ok[code]
    words = words_of(good, k)
    N, oj = len(words), k // 2
    val = 0.5 * (((words[:, oj] >> 1) & 1) + ((words[:, oj] >> 4) & 1)).astype(float)
    L, R, T, B = lp_keys(words)
    uH, invH = np.unique(np.r_[L, R], return_inverse=True)
    uV, invV = np.unique(np.r_[T, B], return_inverse=True)
    nH, nV = len(uH), len(uV)
    nv = 1 + nH + nV
    r = np.arange(N)
    A = sp.csc_matrix((np.r_[-np.ones(N), -np.ones(N), np.ones(N), np.ones(N), -np.ones(N)],
                       (np.r_[r, r, r, r, r], np.r_[np.zeros(N, dtype=np.int64), 1 + invH[:N], 1 + invH[N:],
                                                   1 + nH + invV[:N], 1 + nH + invV[N:]])), shape=(N, nv))
    A.sum_duplicates()
    A.eliminate_zeros()
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "on")
    inf = highspy.kHighsInf
    Lp = highspy.HighsLp()
    Lp.num_col_, Lp.num_row_ = nv, N
    c = np.zeros(nv); c[0] = 1
    Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = c, np.full(nv, -inf), np.full(nv, inf)
    Lp.row_lower_, Lp.row_upper_ = np.full(N, -inf), -val
    Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
    Lp.a_matrix_.value_ = A.data
    t0 = time.time()
    h.passModel(Lp)
    h.run()
    sol = h.getSolution()
    v = sol.col_value[0]
    mu = -np.array(sol.row_dual)
    S = np.flatnonzero(mu > 1e-9)
    fr = [Fraction(float(m)).limit_denominator(10000) for m in mu[S]]
    den = sorted({f.denominator for f in fr})
    print(f"3x{k} {tag}: value {v:.9f} ~ {Fraction(v).limit_denominator(1000)}; vertex support {len(S)} words, "
          f"mass denominators {den[:10]} ({time.time() - t0:.0f}s)", flush=True)
    sw = words[S]
    g = np.zeros(len(S), dtype=int)
    cls = []
    for j in range(k - 2):
        cc = code[sw[:, j], sw[:, j + 1], sw[:, j + 2]]
        gl = ~ok[cc]
        g += gl
        cls.append(np.where(gl, canon[cc], -1))
    cls = np.array(cls).T
    # vertical successor graph on the support
    top = {}
    for n, w in enumerate(sw):
        top.setdefault(tuple(w[:-1]), []).append(n)
    succ = [top.get(tuple(w[1:]), []) for w in sw]
    outdeg = np.array([len(s) for s in succ])
    print(f"  successors per support word: min {outdeg.min()}, max {outdeg.max()}, "
          f"words with one successor {int((outdeg == 1).sum())}", flush=True)
    phi = float((mu[S] * glue3[sw[:, oj - 1], sw[:, oj], sw[:, oj + 1]]).sum())
    print(f"  glue frequency of the centre window {phi:.6f}", flush=True)
    json.dump({'k': k, 'value': v, 'words': sw.tolist(), 'mass': mu[S].tolist(), 'glue': g.tolist(),
               'classes': cls.tolist()}, open(f'logs/thin_vertex_3{k}_{tag}.json', 'w'))


if __name__ == '__main__':
    main()
