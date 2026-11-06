"""Option A (ROADMAP "Toward a full proof"): an extreme optimal pseudo-measure of the coupled thin LP.

The A2-only 3 x k thin LP with the 90-degree rotation coupled in (p2_thin_rot.py), solved without
the symmetry reduction (all words; interior point with crossover, so the solution is a vertex).
Without the reduction the coupling is m(s) = m(rot s) for every 3x3 sub-window code s; averaging
over the shape group keeps it, so the value is that of p2_thin_rot.py.  Writes the support (words,
masses, glue windows relative to the 1 191 set) to logs/thin_vertex_3K_TAG.json in the format of
p2_thin_vertex.py, for p2_thin_seams.py.
usage: K=8 [TAG=rotA2] [ROT=1] python3 p2_rot_vertex.py   (run from search/)"""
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
from p2_thin_rot import code_map


def main():
    k = int(os.environ.get('K', '8'))
    rot = os.environ.get('ROT', '1') == '1'
    tag = os.environ.get('TAG', 'rotA2' if rot else 'A2')
    W3, ok, adm = tables()
    ok2 = ok.copy()
    ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
    canon = canon_table()
    code = row_codes()
    words = words_of((adm & ok2)[code], k)
    N, oj = len(words), k // 2
    val = 0.5 * (((words[:, oj] >> 1) & 1) + ((words[:, oj] >> 4) & 1)).astype(float)
    L, R, T, B = lp_keys(words)
    uH, invH = np.unique(np.r_[L, R], return_inverse=True)
    uV, invV = np.unique(np.r_[T, B], return_inverse=True)
    nH, nV = len(uH), len(uV)
    r = np.arange(N)
    rows = [r] * 5
    cols = [np.zeros(N, dtype=np.int64), 1 + invH[:N], 1 + invH[N:], 1 + nH + invV[:N], 1 + nH + invV[N:]]
    vals = [-np.ones(N), -np.ones(N), np.ones(N), np.ones(N), -np.ones(N)]
    nq = 0
    if rot:
        rho = code_map(lambda i, j, t: (2 - j, i, t))
        S = [code[words[:, j], words[:, j + 1], words[:, j + 2]] for j in range(k - 2)]
        used = np.unique(np.concatenate(S + [rho[s] for s in S]))
        qcol = -np.ones(1 << 18, dtype=np.int64)
        qcol[used] = np.arange(len(used))
        nq = len(used)
        for s in S:                       # + q(s) - q(rho s) per sub-window
            rows += [r, r]
            cols += [1 + nH + nV + qcol[s], 1 + nH + nV + qcol[rho[s]]]
            vals += [np.ones(N), -np.ones(N)]
    nv = 1 + nH + nV + nq
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, nv))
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
    Sx = np.flatnonzero(mu > 1e-9)
    fr = [Fraction(float(m)).limit_denominator(100000) for m in mu[Sx]]
    den = sorted({f.denominator for f in fr})
    print(f"3x{k} {tag}: {N} words, value {v:.9f} ~ {Fraction(v).limit_denominator(10000)}; vertex support "
          f"{len(Sx)} words, mass denominators {den[:8]} ({time.time() - t0:.0f}s)", flush=True)
    sw = words[Sx]
    g = np.zeros(len(Sx), dtype=int)
    cls = []
    for j in range(k - 2):
        cc = code[sw[:, j], sw[:, j + 1], sw[:, j + 2]]
        gl = ~ok[cc]
        g += gl
        cls.append(np.where(gl, canon[cc], -1))
    json.dump({'k': k, 'value': v, 'words': sw.tolist(), 'mass': mu[Sx].tolist(), 'glue': g.tolist(),
               'classes': np.array(cls).T.tolist()}, open(f'logs/thin_vertex_3{k}_{tag}.json', 'w'))


if __name__ == '__main__':
    main()
