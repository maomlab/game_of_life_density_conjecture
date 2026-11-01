"""Oscillators with a space-time period vector S = (a, b, k), k >= 1: life^[k] x is x moved by
(a, b), i.e. (life^[k] x)(w + (a, b)) = x(w), and the space-time lift satisfies y(u + S) = y(u).
(S = (0, 0, 1): still lifes; S = (0, 0, k): period dividing k.)  Every cell of space-time is
equivalent to one in layers 0..k-1, so a window of k layers carries Life constraints whose
targets wrap around through S.
LP probe: python3 st_twist.py a b k w h [nowrap|split|avg]   (window w x h in each of k layers;
nowrap/split restrict the transfers; avg drops the time transfer and averages the objective over
the k layers of the origin column instead)"""
import sys
import numpy as np
import scipy.sparse as sp
from gcert_export import OFFS, admissible


def rep(q, S):
    a, b, k = S
    m = q[2] // k
    return (q[0] - m * a, q[1] - m * b, q[2] - m * k)


def st_window(S, w, h, wrap_terms=True, split=False):
    k = S[2]
    xs = range(-((w - 1) // 2), w // 2 + 1)
    ys = range(-((h - 1) // 2), h // 2 + 1)
    W = [(i, j, t) for t in range(k) for i in xs for j in ys]
    Wi = set(W)
    cons = []
    for (i, j, t) in W:
        tgt = rep((i, j, t + 1), S)
        if tgt not in Wi:
            continue
        vis, ivp = [], []
        for (dx, dy) in OFFS:
            r = rep((i + dx, j + dy, t), S)
            if r in Wi:
                vis.append((dx, dy)); ivp.append(r)
        if len(vis) >= 5:
            cons.append(((i, j, t), vis, ivp, tgt))
    terms = []
    for d in [(1, 0, 0), (0, 1, 0)] + ([(0, 0, 1)] if k > 1 else []):
        sup = [q for q in W if (rep((q[0] + d[0], q[1] + d[1], q[2] + d[2]), S) in Wi if wrap_terms
                                else (q[0] + d[0], q[1] + d[1], q[2] + d[2]) in Wi)]
        if split and d == (0, 0, 1):
            for t in range(k):
                part = [q for q in sup if q[2] == t]
                if part:
                    terms.append((d, part))
        elif sup:
            terms.append((d, sup))
    return W, cons, terms


def keys(P, idx, pts, d, S):
    out = np.zeros(len(P), dtype=np.int64)
    for n, q in enumerate(pts):
        out |= ((P >> idx[rep((q[0] + d[0], q[1] + d[1], q[2] + d[2]), S)]) & 1) << n
    return out


def lp_value(W, cons, terms, S, avg=False):
    import highspy
    pats = admissible(W, cons)
    idx = {q: n for n, q in enumerate(W)}
    N = len(pats)
    offs, nv = [], 1
    for d, pts in terms:
        offs.append(nv)
        nv += 1 << len(pts)
    r = np.arange(N)
    rows = [r]; cols = [np.zeros(N, dtype=np.int64)]; vals = [-np.ones(N)]
    for (d, pts), o in zip(terms, offs):
        rows += [r, r]; cols += [o + keys(pats, idx, pts, d, S), o + keys(pats, idx, pts, (0, 0, 0), S)]
        vals += [np.ones(N), -np.ones(N)]
    A = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                      shape=(N, nv))
    A.sum_duplicates(); A.eliminate_zeros()
    if avg:     # time average of the origin column; no time transfer needed
        val = sum(((pats >> idx[(0, 0, t)]) & 1) for t in range(S[2])).astype(float) / S[2]
    else:
        val = ((pats >> idx[(0, 0, 0)]) & 1).astype(float)
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm"); h.setOptionValue("run_crossover", "off")
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = N
    cost = np.zeros(nv); cost[0] = 1
    lo = np.full(nv, -20.0); hi = np.full(nv, 20.0); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(N, -inf); lp.row_upper_ = -val
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    return np.array(h.getSolution().col_value)[0], N


if __name__ == "__main__":
    a, b, k, w, h = map(int, sys.argv[1:6])
    S = (a, b, k)
    W, cons, terms = st_window(S, w, h, wrap_terms=len(sys.argv) <= 6 or sys.argv[6] == 'split',
                              split=len(sys.argv) > 6 and sys.argv[6] == 'split')
    avg = len(sys.argv) > 6 and sys.argv[6] == 'avg'
    if avg:
        terms = [(d, pts) for d, pts in terms if d != (0, 0, 1)]
    v, N = lp_value(W, cons, terms, S, avg)
    print(f"{'avg ' if avg else ''}S={S} window {w}x{h}x{k} |W|={len(W)} cons={len(cons)} patterns={N} LP={v:.9f}",
          flush=True)
