"""Period-k LP with time-structured tables, by cutting planes with a max-plus oracle (roadmap E8).

All Life constraints of the window (k layers of a 3 x 3 block, the last wrapping to the first)
act between consecutive layers, so the admissible patterns are exactly the closed walks of length
k in the *layer graph*: nodes are the 512 patterns of one 3 x 3 layer, and P -> P' is an edge when
the five constraints of the layer (centre, 8 visible neighbours; edge centres, 5 visible) allow P'
to follow P.  With time-structured tables (the e1 / e2 table is a sum over t of one table g on
two consecutive layers minus a column / row, as in ext/pk_struct_gpu.py) the certificate value of
a walk is a sum of edge weights

    f(P, P') = P(0)/k + g1(slice'(P, P')) - g1(slice(P, P')) + g2(...) - g2(...),

so the most violated pattern for any k is found by max-plus matrix powers (512 x 512), without
enumerating patterns.  The master LP (8193 variables) is solved by HiGHS on the walks found so
far.  usage: python3 pk_maxplus.py k [iterations]"""
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy

OFFS = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]
CELLS = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
CI = {c: n for n, c in enumerate(CELLS)}
NEG = -1e18


def bit(P, c):
    return (P >> CI[c]) & 1


def layer_graph():
    """adjacency of the layer graph: the five constraints with >= 5 visible neighbours"""
    P = np.arange(512)[:, None]
    Q = np.arange(512)[None, :]
    ok = np.ones((512, 512), dtype=bool)
    for b in CELLS:
        vis = [(b[0] + dx, b[1] + dy) for dx, dy in OFFS if (b[0] + dx, b[1] + dy) in CI]
        if len(vis) < 5:
            continue
        cnt = sum(bit(P, c) for c in vis)
        cur, nxt = bit(P, b), bit(Q, b)
        good = np.zeros((512, 512), dtype=bool)
        for e in range(8 - len(vis) + 1):
            c = cnt + e
            good |= np.where(cur == 1, (c == 2) | (c == 3), c == 3) == (nxt == 1)
        ok &= good
    return ok


def slice_key(cells, shift):
    """key (12 bits) of `cells` translated by `shift` in two consecutive layers P, P'"""
    P = np.arange(512)[:, None]
    Q = np.arange(512)[None, :]
    out = np.zeros((512, 512), dtype=np.int64)
    n = 0
    for L in (P, Q):
        for (i, j) in cells:
            out |= bit(L, (i + shift[0], j + shift[1])) << n
            n += 1
    return out


C1 = [(i, j) for i in (-1, 0) for j in (-1, 0, 1)]
C2 = [(i, j) for i in (-1, 0, 1) for j in (-1, 0)]
K = [(slice_key(C1, (0, 0)), slice_key(C1, (1, 0))), (slice_key(C2, (0, 0)), slice_key(C2, (0, 1)))]


def weights(g, k, adj):
    f = np.broadcast_to((np.arange(512) >> CI[(0, 0)] & 1)[:, None] / k, (512, 512)).copy()
    for m, (k0, k1) in enumerate(K):
        gm = g[m * 4096:(m + 1) * 4096]
        f += gm[k1] - gm[k0]
    f[~adj] = NEG
    return f


def best_walks(f, k):
    """for every start s, the best closed walk of length k through s (value, walk)"""
    D = np.full((512, 512), NEG)
    np.fill_diagonal(D, 0.0)
    arg = []
    for _ in range(k):
        newD = np.empty_like(D)
        A = np.empty((512, 512), dtype=np.int16)
        for r in range(0, 512, 64):
            T = D[r:r + 64, :, None] + f[None, :, :]
            A[r:r + 64] = T.argmax(1)
            newD[r:r + 64] = T.max(1)
        D = newD
        arg.append(A)
    vals = np.diag(D).copy()
    walks = []
    for s in range(512):
        w = [s]
        node = s
        for t in range(k - 1, -1, -1):
            node = int(arg[t][s, node])
            w.append(node)
        walks.append(w[::-1][:k])         # P_0, ..., P_{k-1}, with P_0 = s
    return vals, walks


def row_of(walk, k):
    """coefficients of a walk's value in the variables (g1, g2), and its constant part"""
    coef = {}
    const = 0.0
    for t in range(k):
        P, Q = walk[t], walk[(t + 1) % k]
        const += ((P >> CI[(0, 0)]) & 1) / k
        for m, (k0, k1) in enumerate(K):
            a, b = m * 4096 + int(k1[P, Q]), m * 4096 + int(k0[P, Q])
            coef[a] = coef.get(a, 0) + 1
            coef[b] = coef.get(b, 0) - 1
    return {j: v for j, v in coef.items() if v != 0}, const


def solve_master(rows, nv=8192):
    h = highspy.Highs(); h.setOptionValue("output_flag", False)
    inf = highspy.kHighsInf
    R, Cc, V, ub = [], [], [], []
    for r, (coef, const) in enumerate(rows):
        R.append(r); Cc.append(0); V.append(-1.0)           # -c
        for j, v in coef.items():
            R.append(r); Cc.append(1 + j); V.append(float(v))
        ub.append(-const)
    A = sp.csc_matrix((V, (R, Cc)), shape=(len(rows), nv + 1))
    lp = highspy.HighsLp(); lp.num_col_ = nv + 1; lp.num_row_ = len(rows)
    cost = np.zeros(nv + 1); cost[0] = 1
    lo = np.full(nv + 1, -20.0); hi = np.full(nv + 1, 20.0); lo[0] = -inf; hi[0] = inf
    lp.col_cost_ = cost; lp.col_lower_ = lo; lp.col_upper_ = hi
    lp.row_lower_ = np.full(len(rows), -inf); lp.row_upper_ = np.array(ub)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32); lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h.passModel(lp); h.run()
    x = np.array(h.getSolution().col_value)
    return x[0], x[1:]


if __name__ == "__main__":
    k = int(sys.argv[1])
    iters = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    t0 = time.time()
    adj = layer_graph()
    print(f"k={k}: layer graph with {adj.sum()} edges", flush=True)
    g = np.zeros(8192)
    rows, seen = [], set()
    c = -np.inf
    for it in range(iters):
        vals, walks = best_walks(weights(g, k, adj), k)
        top = vals.max()
        new = 0
        for s in np.argsort(-vals):
            if vals[s] <= c + 1e-9:
                break
            key = tuple(walks[s])
            rot = min(key[i:] + key[:i] for i in range(k))     # walks up to rotation
            if rot in seen:
                continue
            seen.add(rot)
            rows.append(row_of(list(rot), k))
            new += 1
        print(f"  iter {it}: master c = {c:.9f}, oracle max = {top:.9f}, rows {len(rows)} "
              f"(+{new}) ({time.time() - t0:.0f}s)", flush=True)
        if top <= c + 1e-9:
            break
        c, g = solve_master(rows)
    print(f"k={k} structured LP value {c:.9f} (oracle {top:.9f}); rows {len(rows)}")
    np.save(f"logs/pk_maxplus_{k}.npy", np.concatenate([[c], g]))
