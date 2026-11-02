"""The cheapest fake solution: the optimum of the cols x rows period-2 LP with objective
density - lam * [glue] for lam just below the threshold lam* of p2_glue_tradeoff.py (thresh), i.e.
on the last linear piece of max(density - lam * glue), where every optimum has the same density and
glue frequency.  3x3 (lam = 0.2, lam* = 1/4): simplex with crossover gives a vertex (glue frequency
2/39, density 20/39).  Larger windows (3x4: lam = 0.07, lam* = 3/40): IPM without crossover gives
the optimum of maximal support, i.e. every pattern used by some cheapest fake solution.  Patterns
and weights are saved to logs/p2_vertex_KL.npy (code, weight * 156 * 10^6, glue flag; exact for 3x3)
for p2_glue_torus.py (VERTEX=1) and p2_glue_cluster.py (FAKE=1).
usage: python3 p2_glue_vertex.py [COLS ROWS LAM]      (default 3 3 0.2; run from search/)"""
import sys
import time
import numpy as np
k, l, lam = (int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])) if len(sys.argv) > 3 else (3, 3, 0.2)
sys.argv = ['p2_glue_tradeoff.py', str(k), str(l)]
src = open('p2_glue_tradeoff.py').read()
exec(src[:src.index('print(f"{k}x{l}: {N} admissible')])
t0 = time.time()
v = dens - lam * glue
h = highspy.Highs(); h.setOptionValue("output_flag", False)
if (k, l) == (3, 3):
    h.setOptionValue("solver", "simplex")
else:
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
inf = highspy.kHighsInf; L = highspy.HighsLp(); L.num_col_ = nv; L.num_row_ = N
c = np.zeros(nv); c[0] = 1; lo_ = np.full(nv, -30.0); hi_ = np.full(nv, 30.0); lo_[0] = -inf; hi_[0] = inf
L.col_cost_ = c; L.col_lower_ = lo_; L.col_upper_ = hi_; L.row_lower_ = np.full(N, -inf); L.row_upper_ = -v
L.a_matrix_.format_ = highspy.MatrixFormat.kColwise; L.a_matrix_.start_ = A.indptr.astype(np.int32)
L.a_matrix_.index_ = A.indices.astype(np.int32); L.a_matrix_.value_ = A.data
h.passModel(L); h.run()
mu = -np.array(h.getSolution().row_dual); mu[mu < 1e-10] = 0; mu /= mu.sum()
sup = np.where(mu > 0)[0]
print(f"{k}x{l}, lam {lam}: value {h.getSolution().col_value[0]:.9f}; support {len(sup)} patterns "
      f"({glue[sup].sum()} glue); density {np.dot(mu, dens):.6f}; glue frequency {mu[glue].sum():.6f} "
      f"({time.time() - t0:.0f}s)", flush=True)
if (k, l) == (3, 3):
    print(f"  weights * 156: {sorted(set(np.round(mu[sup] * 156, 6)))}", flush=True)
else:
    gw = np.sort(mu[sup][glue[sup]])[::-1]
    print(f"  glue weights: largest {np.round(gw[:10], 5).tolist()}; patterns carrying 50/90/99% of the "
          f"glue mass: {[int(np.searchsorted(np.cumsum(gw), q * gw.sum()) + 1) for q in (0.5, 0.9, 0.99)]}",
          flush=True)
np.save(f'logs/p2_vertex_{k}{l}.npy', np.stack([pats[sup], np.round(mu[sup] * 156 * 1e6).astype(np.int64),
                                               glue[sup].astype(np.int64)], axis=1))
