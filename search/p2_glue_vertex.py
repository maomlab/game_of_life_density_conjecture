"""The cheapest fake solution: the vertex of the 3x3 period-2 LP with objective density - lam * [glue]
at lam = 0.2 (glue frequency 2/39, density 20/39; it sets the slope 1/4 of p2_glue_tradeoff.py).
Simplex with crossover gives a vertex (minimal support); the patterns and weights are saved to
logs/p2_vertex_33.npy (code, weight * 156, glue flag) for reconstruction.
usage: python3 p2_glue_vertex.py      (run from search/)"""
import sys
import numpy as np
sys.argv = ['p2_glue_tradeoff.py', '3', '3']
src = open('p2_glue_tradeoff.py').read()
exec(src[:src.index('print(f"{k}x{l}: {N} admissible')])
v = dens - 0.2 * glue
h = highspy.Highs(); h.setOptionValue("output_flag", False); h.setOptionValue("solver", "simplex")
inf = highspy.kHighsInf; L = highspy.HighsLp(); L.num_col_ = nv; L.num_row_ = N
c = np.zeros(nv); c[0] = 1; lo_ = np.full(nv, -30.0); hi_ = np.full(nv, 30.0); lo_[0] = -inf; hi_[0] = inf
L.col_cost_ = c; L.col_lower_ = lo_; L.col_upper_ = hi_; L.row_lower_ = np.full(N, -inf); L.row_upper_ = -v
L.a_matrix_.format_ = highspy.MatrixFormat.kColwise; L.a_matrix_.start_ = A.indptr.astype(np.int32)
L.a_matrix_.index_ = A.indices.astype(np.int32); L.a_matrix_.value_ = A.data
h.passModel(L); h.run()
mu = -np.array(h.getSolution().row_dual); mu[mu < 1e-10] = 0; mu /= mu.sum()
sup = np.where(mu > 0)[0]
print(f"value {h.getSolution().col_value[0]:.9f}; support {len(sup)} patterns; density {np.dot(mu, dens):.6f}; "
      f"glue frequency {mu[glue].sum():.6f}; weights * 156: {sorted(set(np.round(mu[sup] * 156, 6)))}", flush=True)
np.save('logs/p2_vertex_33.npy', np.stack([pats[sup], np.round(mu[sup] * 156 * 1e6).astype(np.int64),
                                          glue[sup].astype(np.int64)], axis=1))
