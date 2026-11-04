"""Largest glue frequency phi of a 3 x k thin pseudo-measure restricted to the allowed windows plus
the CLASS motifs (simplex).  usage: CLASS=0x..,0x.. python3 p2_thin_maxphi.py K   (run from search/)"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.sparse as sp, highspy
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, words_of, lp_keys
k = int(sys.argv[1])
W3, ok, adm = tables(); canon = canon_table()
M = np.array(sorted(int(c, 16) for c in os.environ['CLASS'].split(',')))
code = row_codes()
good = adm[code] & (ok[code] | np.isin(canon[code], M))
glue3 = adm[code] & ~ok[code]
words = words_of(good, k)
N = len(words); oj = k // 2
g = glue3[words[:, oj - 1], words[:, oj], words[:, oj + 1]].astype(float)
L, R, T, B = lp_keys(words)
uH, invH = np.unique(np.r_[L, R], return_inverse=True)
uV, invV = np.unique(np.r_[T, B], return_inverse=True)
nH, nV = len(uH), len(uV); nv = 1 + nH + nV
r = np.arange(N)
A = sp.csc_matrix((np.r_[-np.ones(N), -np.ones(N), np.ones(N), np.ones(N), -np.ones(N)],
                   (np.r_[r, r, r, r, r], np.r_[np.zeros(N, dtype=np.int64), 1 + invH[:N], 1 + invH[N:], 1 + nH + invV[:N], 1 + nH + invV[N:]])), shape=(N, nv))
A.sum_duplicates(); A.eliminate_zeros()
h = highspy.Highs(); h.setOptionValue("output_flag", False)
inf = highspy.kHighsInf
Lp = highspy.HighsLp(); Lp.num_col_, Lp.num_row_ = nv, N
c = np.zeros(nv); c[0] = 1
lo, hi = np.full(nv, -inf), np.full(nv, inf)
Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = c, lo, hi
Lp.row_lower_, Lp.row_upper_ = np.full(N, -inf), -g
Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
Lp.a_matrix_.value_ = A.data
t0 = time.time(); h.passModel(Lp); h.run()
print(f"3x{k}: {N} words, max phi = {h.getSolution().col_value[0]:.3e}, status {h.modelStatusToString(h.getModelStatus())} ({time.time()-t0:.0f}s)")
