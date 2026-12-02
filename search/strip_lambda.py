"""lambda(w) for narrow strips, exactly (ROADMAP track B, B.1; §6 row 7; 2026-12-01).

lambda(w) = lim_L max (#S - #D) / L over w x L strips of period-2 configurations, with the Life rule
(both directions) imposed on the strip's cells only, so the columns beside it are free.  A
configuration is a walk over rows. A state is a pair of rows of W = w + 2 columns (2 bits per cell:
the two generations), and an edge is a 3-row window whose middle row satisfies Life at the w central
cells.  The weight is (#S - #D) of the middle row's central cells, and lambda(w) is the maximum
cycle mean (Karp's algorithm on the trimmed graph).
HB in strips (csrc/hb_strip, Life on the strip only, widths <= 5) gives lambda(w) <= 1; the SAT
examples give lambda = 1 for w = 1, 3, 4, 5 and lambda(2) >= 2/3.
usage (from search/): python3 strip_lambda.py W"""
import sys
from fractions import Fraction
import numpy as np


def life_ok(w):
    """For W = w + 2 columns and 6 bits per column (rows 0..2 of generation t at bit r + 3t),
    the windows (W columns) whose middle row satisfies Life both ways at the central cells."""
    W = w + 2
    nb = 6 * W
    idx = np.arange(1 << nb, dtype=np.int64)
    cell = lambda col, r, t: (idx >> (6 * col + r + 3 * t)) & 1
    ok = np.ones(len(idx), dtype=bool)
    wt = np.zeros(len(idx), dtype=np.int64)
    for col in range(1, W - 1):
        for t in (0, 1):
            nsum = sum(cell(col + dc, 1 + dr, t) for dc in (-1, 0, 1) for dr in (-1, 0, 1)) - cell(col, 1, t)
            alive = cell(col, 1, t)
            nxt = (nsum == 3) | ((alive == 1) & (nsum == 2))
            ok &= nxt == cell(col, 1, 1 - t)
        a0, a1 = cell(col, 1, 0), cell(col, 1, 1)
        wt += (a0 & a1) - ((1 - a0) & (1 - a1))
    return idx[ok], wt[ok]


def rows_of(win, W, r0):
    """the two rows r0, r0+1 of a window, as a 4W-bit key (per column: row r0 gen 0, gen 1, row r0+1
    gen 0, gen 1)"""
    key = np.zeros(len(win), dtype=np.int64)
    for col in range(W):
        for k, (r, t) in enumerate(((r0, 0), (r0, 1), (r0 + 1, 0), (r0 + 1, 1))):
            key |= ((win >> (6 * col + r + 3 * t)) & 1) << (4 * col + k)
    return key


def max_cycle_mean(src, dst, wt):
    """Karp's algorithm on each strongly connected component (vectorized over edges)."""
    import scipy.sparse as sp
    from scipy.sparse.csgraph import connected_components
    nodes, inv = np.unique(np.concatenate([src, dst]), return_inverse=True)
    s, d = inv[:len(src)], inv[len(src):]
    n = len(nodes)
    G = sp.csr_matrix((np.ones(len(s)), (s, d)), shape=(n, n))
    _, lab = connected_components(G, directed=True, connection='strong')
    best = None
    inside = lab[s] == lab[d]
    for k in np.unique(lab[s][inside]):
        m = inside & (lab[s] == k)
        vs = np.unique(np.concatenate([s[m], d[m]]))
        loc = np.full(n, -1); loc[vs] = np.arange(len(vs))
        ss, dd, ww = loc[s[m]], loc[d[m]], wt[m]
        N = len(vs)
        NEG = -10 ** 9
        D = np.full((N + 1, N), NEG, dtype=np.int64)
        D[0, 0] = 0
        for i in range(1, N + 1):
            cand = np.where(D[i - 1][ss] > NEG, D[i - 1][ss] + ww, NEG)
            row = np.full(N, NEG, dtype=np.int64)
            np.maximum.at(row, dd, cand)
            D[i] = row
        # Karp: max over v of min over i of (D[N][v] - D[i][v]) / (N - i)
        val = None
        for v in range(N):
            if D[N, v] <= NEG:
                continue
            mn = min(Fraction(int(D[N, v] - D[i, v]), N - i) for i in range(N) if D[i, v] > NEG)
            val = mn if val is None or mn > val else val
        if val is not None and (best is None or val > best[0]):
            best = (val, N)
    return best


def exceeds(src, dst, wt, p, q, maxpass=100000):
    """Is there a cycle of mean > p/q?  Bellman-Ford longest paths (floored at 0) with weights
    q wt - p diverge iff there is a positive cycle; if they converge, also report whether the tight
    subgraph has a cycle (mean exactly p/q)."""
    import scipy.sparse as sp
    from scipy.sparse.csgraph import connected_components
    nodes, inv = np.unique(np.concatenate([src, dst]), return_inverse=True)
    s, d = inv[:len(src)], inv[len(src):]
    n = len(nodes)
    c = q * wt - p
    order = np.argsort(s, kind='stable'); s, d, c = s[order], d[order], c[order]
    us, starts = np.unique(s, return_index=True)
    V = np.zeros(n, dtype=np.int64)
    bound = n * (abs(c).max() + 1)
    for it in range(maxpass):
        Vn = V.copy(); Vn[us] = np.maximum(0, np.maximum.reduceat(c + V[d], starts))
        if np.array_equal(Vn, V):
            break
        if Vn.max() > bound:
            return True, None
        V = Vn
    tight = c + V[d] == V[s]
    G = sp.csr_matrix((np.ones(int(tight.sum())), (s[tight], d[tight])), shape=(n, n))
    _, lab = connected_components(G, directed=True, connection='strong')
    cyc = bool(np.any(lab[s[tight]] == lab[d[tight]]))
    return False, cyc


def main(w):
    W = w + 2
    win, wt = life_ok(w)
    a, b = rows_of(win, W, 0), rows_of(win, W, 1)
    # trim to states on bi-infinite walks
    keep = np.ones(len(win), dtype=bool)
    while True:
        heads = np.unique(b[keep]); tails = np.unique(a[keep])
        k2 = keep & np.isin(a, heads) & np.isin(b, tails)
        if k2.sum() == keep.sum():
            break
        keep = k2
    print(f"w = {w}: {len(win)} Life windows, {keep.sum()} on bi-infinite walks", flush=True)
    if w == 1:
        best = max_cycle_mean(a[keep], b[keep], wt[keep])
        print(f"w = {w}: lambda = {best[0]} (= {float(best[0]):.6f}; component of {best[1]} states)", flush=True)
        return
    for p, q in ((2, 3), (3, 4), (4, 5), (1, 1)):
        pos, cyc = exceeds(a[keep], b[keep], wt[keep], p, q)
        print(f"w = {w}: cycle of mean > {p}/{q}: {pos}" + ("" if pos else f"; mean exactly {p}/{q} attained: {cyc}"), flush=True)
        if not pos:
            break


if __name__ == '__main__':
    main(int(sys.argv[1]))
