"""The full 3 x k thin-window period-2 LP solved directly, and the glue classes (up to the 16
symmetries) that carry mass in its optimal pseudo-measure (row duals of the interior-point
solution, which lies in the relative interior of the optimal face).  Writes
logs/thin_support_3K.json: [class, mass] by decreasing mass.
usage: python3 p2_thin_support.py K   (run from search/)"""
import sys, json, time
import numpy as np, scipy.sparse as sp, highspy
from p2_family_core import tables
from p2_glue_vocab import canon_table
from p2_thin_colgen import row_codes, words_of, lp_keys
k = int(sys.argv[1])
W3, ok, adm = tables(); canon = canon_table()
per = json.load(open('logs/p2_glue_vocab.json'))
crystal = set().union(*map(set, per.values()))
code = row_codes()
words = words_of(adm[code], k)
N = len(words); oj = k // 2
val = 0.5 * (((words[:, oj] >> 1) & 1) + ((words[:, oj] >> 4) & 1)).astype(float)
L, R, T, B = lp_keys(words)
uH, invH = np.unique(np.r_[L, R], return_inverse=True)
uV, invV = np.unique(np.r_[T, B], return_inverse=True)
nH, nV = len(uH), len(uV); nv = 1 + nH + nV
r = np.arange(N)
A = sp.csc_matrix((np.r_[-np.ones(N), -np.ones(N), np.ones(N), np.ones(N), -np.ones(N)],
                   (np.r_[r, r, r, r, r], np.r_[np.zeros(N, dtype=np.int64), 1 + invH[:N], 1 + invH[N:], 1 + nH + invV[:N], 1 + nH + invV[N:]])), shape=(N, nv))
A.sum_duplicates(); A.eliminate_zeros()
h = highspy.Highs(); h.setOptionValue("output_flag", False)
h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
h.setOptionValue("ipm_optimality_tolerance", 1e-10)
inf = highspy.kHighsInf
Lp = highspy.HighsLp(); Lp.num_col_, Lp.num_row_ = nv, N
c = np.zeros(nv); c[0] = 1
lo, hi = np.full(nv, -highspy.kHighsInf), np.full(nv, highspy.kHighsInf); lo[0], hi[0] = -inf, inf
Lp.col_cost_, Lp.col_lower_, Lp.col_upper_ = c, lo, hi
Lp.row_lower_, Lp.row_upper_ = np.full(N, -inf), -val
Lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
Lp.a_matrix_.start_, Lp.a_matrix_.index_ = A.indptr.astype(np.int32), A.indices.astype(np.int32)
Lp.a_matrix_.value_ = A.data
t0 = time.time(); h.passModel(Lp); h.run()
sol = h.getSolution()
x = np.array(sol.col_value); mu = -np.array(sol.row_dual)
print(f"3x{k}: {N} words, value {x[0]:.6f}, sum mu {mu.sum():.4f} ({time.time()-t0:.0f}s)")
mass = {}
for j in range(k - 2):
    cc = code[words[:, j], words[:, j + 1], words[:, j + 2]]
    g = ~ok[cc]
    for cl, m in zip(canon[cc[g]], mu[g]):
        mass[cl] = mass.get(cl, 0) + m
tot = sum(mass.values())
items = sorted(mass.items(), key=lambda t: -t[1])
for thr in (1e-3, 1e-4, 1e-5, 1e-6):
    S = [c for c, m in items if m > thr]
    print(f"  classes with mass > {thr:g}: {len(S)} ({len(set(S) - crystal)} outside crystals)")
print("  top:", ", ".join(f"{c:#07x}{'*' if c in crystal else ''} {m/tot:.3f}" for c, m in items[:25]))
json.dump([[int(c), float(m)] for c, m in items], open(f'logs/thin_support_3{k}.json', 'w'))
