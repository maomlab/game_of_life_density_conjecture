"""Local flow rule plus defect transport for HB in period 2 (ROADMAP, track B, "main bet", 2026-11-27).

Units are half-units of flow.  HB asks for an edge flow with |flow| <= 1 whose net outflow is >= 2
at stators, in [-2, 0] at dead cells and 0 at rotors.

1. *Fit*: an edge-flow rule phi0 whose value depends on a small block around the edge in both
   generations (CTX=RxC, identified under the exchange of the generations; vertical edges use the
   transposed block), |phi0| <= 1, minimizing the average violation of the node conditions over
   every cell of the period-2 orbits of the tori with <= NFIT cells.  Small contexts cannot
   memorize the data, so the violation that remains is forced: the defect charge.
2. *Repair*: on each test configuration, the least-cost extra flow psi (cost |psi| per edge) such
   that phi0 + psi satisfies HB exactly; it exists whenever HB holds there.  Its mean path length is
   cost / mass (exact for a least-cost flow) and its longest path is bounded by the longest path in
   the acyclic graph of positive repair flow; they measure how far the defect charge must travel.  Bounded path
   lengths would make "local rule + bounded-radius correction" a plausible certificate.
Test configurations: every density-1/2 period-2 orbit on tori with <= NTEST cells, the 12 kinds.
usage (from search/): [CTX=1x4] python3 defect_transport.py NFIT NTEST"""
import os
import sys
import time
from collections import Counter
import numpy as np
import scipy.sparse as sp
import highspy

os.environ.setdefault('CTX', '1x4')
import hb_p2_data_rule as D                     # noqa: E402  (contexts, configs, CTX)

INF = highspy.kHighsInf


def solve_lp(c, A, lo, up, clo, cup):
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    lp = highspy.HighsLp()
    lp.num_col_, lp.num_row_ = A.shape[1], A.shape[0]
    lp.col_cost_, lp.col_lower_, lp.col_upper_ = np.asarray(c, float), np.asarray(clo, float), np.asarray(cup, float)
    lp.row_lower_, lp.row_upper_ = np.asarray(lo, float), np.asarray(up, float)
    A = A.tocsc()
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32)
    lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data.astype(float)
    h.passModel(lp)
    h.run()
    return h.modelStatusToString(h.getModelStatus()), np.array(h.getSolution().col_value), h.getInfo().objective_function_value


def cell_types(A, B):
    return (A & B) * 2 + ((1 - A) & (1 - B))          # 2 stator, 1 dead, 0 rotor


def fit(nfit):
    t0 = time.time()
    rows = Counter()
    for A, B in D.configs(nfit):
        H, V = D.contexts(A, B)
        Hl, Vu = np.roll(H, (0, 1), axis=(0, 1)), np.roll(V, (1, 0), axis=(0, 1))
        ty = cell_types(A, B)
        w = 1.0 / A.size                                # every configuration weighs the same
        for r in zip(ty.ravel().tolist(), H.ravel().tolist(), V.ravel().tolist(), Hl.ravel().tolist(), Vu.ravel().tolist()):
            rows[r] += w
    keyH = sorted({r[1] for r in rows} | {r[3] for r in rows})
    keyV = sorted({r[2] for r in rows} | {r[4] for r in rows})
    hi = {k: i for i, k in enumerate(keyH)}
    vi = {k: len(keyH) + i for i, k in enumerate(keyV)}
    nf = len(keyH) + len(keyV)
    rl = list(rows.items())
    ne = len(rl)
    R, C, V, lo, up = [], [], [], [], []
    r = 0
    for e, ((t, h0, v0, hl, vu), w) in enumerate(rl):
        coef = Counter()
        for j, s in ((hi[h0], 1), (vi[v0], 1), (hi[hl], -1), (vi[vu], -1)):
            coef[j] += s
        terms = [(j, s) for j, s in coef.items() if s]
        # net + e >= target_lo  and  net - e <= target_hi
        tlo, thi = {2: (2, INF), 1: (-2, 0), 0: (0, 0)}[t]
        if tlo > -INF:
            for j, s in terms:
                R.append(r); C.append(j); V.append(s)
            R.append(r); C.append(nf + e); V.append(1)
            lo.append(tlo); up.append(INF); r += 1
        if thi < INF:
            for j, s in terms:
                R.append(r); C.append(j); V.append(s)
            R.append(r); C.append(nf + e); V.append(-1)
            lo.append(-INF); up.append(thi); r += 1
    A = sp.csr_matrix((V, (R, C)), shape=(r, nf + ne))
    cost = np.concatenate([np.zeros(nf), [w for _, w in rl]])
    st, x, obj = solve_lp(cost, A, lo, up, np.concatenate([-np.ones(nf), np.zeros(ne)]),
                          np.concatenate([np.ones(nf), np.full(ne, INF)]))
    nconf = sum(w for _, w in rl) / 1.0
    print(f"[{os.environ['CTX']}] fit on tori <= {nfit} cells: {len(rl)} cell patterns, {nf} edge contexts; "
          f"{st}; average defect {obj / max(nconf, 1):.4f} half-units per cell ({time.time() - t0:.0f}s)", flush=True)
    rule = {('H', k): x[hi[k]] for k in keyH}
    rule.update({('V', k): x[vi[k]] for k in keyV})
    return rule


def lookup(rule, kind):
    """Sorted context keys and flow values of one edge orientation (for vectorized lookups)."""
    items = sorted((k, v) for (t, k), v in rule.items() if t == kind)
    return np.array([k for k, _ in items], dtype=np.int64), np.array([v for _, v in items])


def phi_of(keys, vals, ctx):
    pos = np.searchsorted(keys, ctx)
    pos = np.minimum(pos, len(keys) - 1)
    return np.where(keys[pos] == ctx, vals[pos], 0.0)       # unseen contexts carry no flow


def repair(A, B, rule, tables=None):
    """Least-cost correction psi on the torus.  Returns (status, defect, cost, mass, longest), where
    cost / mass is the mean path length of the repair (exact: a least-cost flow decomposes into
    paths whose lengths sum to the cost) and `longest` is the longest path in the acyclic graph
    of positive repair flow (an upper bound on every path of every decomposition)."""
    if tables is None:
        tables = (lookup(rule, 'H'), lookup(rule, 'V'))
    (kH, vH), (kV, vV) = tables
    H, V = D.contexts(A, B)
    n = A.size
    R_, C_ = A.shape
    phH = phi_of(kH, vH, H.ravel())                       # edge (r,c)->(r,c+1)
    phV = phi_of(kV, vV, V.ravel())                       # edge (r,c)->(r+1,c)
    idx = np.arange(n).reshape(R_, C_)
    right, down = np.roll(idx, -1, axis=1).ravel(), np.roll(idx, -1, axis=0).ravel()
    src = np.concatenate([idx.ravel(), idx.ravel()])
    dst = np.concatenate([right, down])
    ph = np.concatenate([phH, phV])
    m = len(src)
    net0 = np.zeros(n)
    np.add.at(net0, src, ph); np.add.at(net0, dst, -ph)
    ty = cell_types(A, B).ravel()
    tlo = np.where(ty == 2, 2.0, np.where(ty == 1, -2.0, 0.0))
    # Only the lower bounds are needed for HB (GolDensity/HalfBoundaryFlow.lean, HBp2_of_flow):
    # stators >= 2, dead >= -2, rotors >= 0.  STRICT=1 restores the old upper bounds (dead <= 0,
    # rotors = 0), which made the repair harder than necessary.
    if os.environ.get('STRICT'):
        thi = np.where(ty == 2, INF, 0.0)
    else:
        thi = np.full(n, INF)
    defect = float(np.sum(np.maximum(0, tlo - net0)) + np.sum(np.maximum(0, np.minimum(net0 - thi, 1e9))))
    # psi = p - q on each edge (p along the edge's orientation), p <= 1 - ph, q <= 1 + ph
    inc = sp.csr_matrix((np.concatenate([np.ones(m), -np.ones(m)]),
                         (np.concatenate([src, dst]), np.concatenate([np.arange(m), np.arange(m)]))), shape=(n, m))
    Amat = sp.hstack([inc, -inc])
    lo = tlo - net0
    up = np.where(thi >= INF, INF, thi - net0)
    st, x, obj = solve_lp(np.ones(2 * m), Amat, lo, up, np.zeros(2 * m), np.concatenate([1 - ph, 1 + ph]))
    if st != "Optimal":
        return st, defect, None, 0.0, 0
    p, q = x[:m], x[m:]
    fu = np.concatenate([src[p > 1e-9], dst[q > 1e-9]])   # positive repair flow u -> v
    fv = np.concatenate([dst[p > 1e-9], src[q > 1e-9]])
    div = np.zeros(n)
    np.add.at(div, src, p - q); np.add.at(div, dst, q - p)
    mass = float(div[div > 0].sum())
    longest = dag_longest(n, fu, fv)
    return st, defect, obj, mass, longest


def dag_longest(n, fu, fv):
    """Longest path (in edges) of the graph u -> v given by the arrays; Kahn's order; a cycle (not
    expected at an optimum) is reported as -1."""
    if len(fu) == 0:
        return 0
    G = sp.csr_matrix((np.ones(len(fu)), (fu, fv)), shape=(n, n))
    indeg = np.asarray((G > 0).sum(axis=0)).ravel()
    dist = np.zeros(n, dtype=np.int64)
    frontier = np.flatnonzero(indeg == 0)
    seen = 0
    indptr, indices = G.indptr, G.indices
    while len(frontier):
        seen += len(frontier)
        nxt = []
        for u in frontier:
            for v in indices[indptr[u]:indptr[u + 1]]:
                if dist[u] + 1 > dist[v]:
                    dist[v] = dist[u] + 1
                indeg[v] -= 1
                if indeg[v] == 0:
                    nxt.append(v)
        frontier = np.array(nxt, dtype=np.int64)
    return int(dist.max()) if seen == n else -1


def main(nfit, ntest):
    rule = fit(nfit)
    from fractions import Fraction
    t0 = time.time()
    stats = []
    tables = (lookup(rule, 'H'), lookup(rule, 'V'))
    for A, B in D.configs(ntest, half_only=True):
        dens = Fraction(int(A.sum() + B.sum()), 2 * A.size)
        if dens != Fraction(1, 2):
            continue
        st, defect, cost, mass, longest = repair(A, B, rule, tables)
        stats.append((A.size, st, defect / A.size, (cost or 0) / A.size, longest,
                      (cost or 0) / mass if mass > 0 else 0.0))
    ok = [s for s in stats if s[1] == "Optimal"]
    print(f"[{os.environ['CTX']}] repaired {len(ok)} of {len(stats)} density-1/2 configurations "
          f"(tori <= {ntest} cells and the 12 kinds) ({time.time() - t0:.0f}s)")
    if ok:
        d = np.array([s[2] for s in ok]); c = np.array([s[3] for s in ok])
        mx = np.array([s[4] for s in ok]); mn = np.array([s[5] for s in ok])
        print(f"  defect per cell: mean {d.mean():.4f}, max {d.max():.4f}; repair cost per cell: mean {c.mean():.4f}, max {c.max():.4f}")
        print(f"  repair path length: mean {mn.mean():.2f}; longest path (bound), distribution: {sorted(Counter(mx.tolist()).items())}")
        big = sorted(ok, key=lambda s: -s[0])[:3]
        for s in big:
            print(f"  largest configurations: {s[0]} cells, defect {s[2]:.4f}, longest path {s[4]}, mean path {s[5]:.2f}")


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
