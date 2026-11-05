"""Checks of the structural note background/period2_life_structural_note (2026-11-05); results in ROADMAP.md.
1. Rational wavevectors of K sigma = 2 sigma: the m with cos(2 pi j/m) >= 0 for every unit j mod m.
2. Complementary oscillators (S = D = empty, F(A) = not A) on cylinders of width w: the core of the
   column graph, compared with the double stripes.
3. Local rigidity: k x k all-rotor patches whose interior cells have exactly 3 opposite neighbours.
4. Where glue sits: class composition (S, D, X, Y) of glue windows vs all windows.
5. Matching radius: least Chebyshev radius R with an injection S -> D (every atlas pattern).
usage (from search/): python3 p2_note_checks.py [logs/atlas_data.json]"""
import json, sys, itertools
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# 1 ------------------------------------------------------------------------------------------------
good_m = [m for m in range(1, 5001)
          if np.all(np.cos(2 * np.pi * np.flatnonzero(np.gcd(np.arange(1, m + 1), m) == 1) / m + 2 * np.pi / m) >= -1e-9)]
print("1. moduli m with cos >= 0 at every unit (m <= 5000):", good_m)
# u = 1 + 2 cos(theta) for those: {3, 1, 2}; uv = 3 forces {u, v} = {3, 1}
# 2 ------------------------------------------------------------------------------------------------
def opp_count_ok(L, M, R, w):
    """columns as int arrays (bit r = X at row r); every middle cell has exactly 3 opposite neighbours"""
    ok = np.ones(L.shape, dtype=bool)
    for r in range(w):
        b = lambda x, rr: (x >> (rr % w)) & 1
        c = b(M, r)
        nb = [b(L, r - 1), b(L, r), b(L, r + 1), b(M, r - 1), b(M, r + 1), b(R, r - 1), b(R, r), b(R, r + 1)]
        ok &= sum((x ^ c) for x in nb) == 3
    return ok
for w in range(1, 9):
    n = 1 << w
    a = np.arange(n ** 3)
    L, M, R = a % n, (a // n) % n, a // (n * n)
    v = opp_count_ok(L, M, R, w)
    E = np.column_stack([L[v] + n * M[v], M[v] + n * R[v]])
    alive = np.zeros(n * n, bool); alive[np.unique(E)] = True
    while True:                                         # trim to states on bi-infinite walks
        e = E[alive[E[:, 0]] & alive[E[:, 1]]]
        out_ = np.zeros(n * n, bool); in_ = np.zeros(n * n, bool)
        out_[e[:, 0]] = True; in_[e[:, 1]] = True
        new = alive & out_ & in_
        if (new == alive).all(): break
        alive = new
    core = set(np.flatnonzero(alive).tolist())
    full = n - 1
    stripes = {c1 + n * c2 for c1, c2 in [(0, 0), (0, full), (full, full), (full, 0)]}   # vertical XXYY
    if w % 4 == 0:
        base = sum(1 << r for r in range(w) if r % 4 in (0, 1))
        for s in range(4):
            c = ((base << s) | (base >> (w - s))) & full
            stripes.add(c + n * c)                                                        # horizontal
    print(f"2. width {w}: {int(v.sum())} valid column triples, core {len(core)} column pairs, "
          f"all double stripes: {core <= stripes and len(core) == len(stripes & core)}  ({sorted(core - stripes)[:4]})")
# 3 ------------------------------------------------------------------------------------------------
def stripe_patterns(k):
    pats = set()
    for s in range(4):
        h = tuple(tuple(int((r + s) % 4 < 2) for c in range(k)) for r in range(k))
        pats.add(h); pats.add(tuple(zip(*h)))
    return pats
for k in (5, 6, 7, 8):
    rows = np.arange(1 << k)
    # triples of rows (a, b, c): middle row interior cells have exactly 3 opposite neighbours
    A, B, Cc = np.meshgrid(rows, rows, rows, indexing='ij')
    ok = np.ones(A.shape, bool)
    for c in range(1, k - 1):
        bit = lambda x, cc: (x >> cc) & 1
        ctr = bit(B, c)
        cnt = sum(bit(X, c + d) ^ ctr for X in (A, Cc) for d in (-1, 0, 1)) + (bit(B, c - 1) ^ ctr) + (bit(B, c + 1) ^ ctr)
        ok &= cnt == 3
    trip = {}
    for a_, b_, c_ in zip(*np.nonzero(ok)):
        trip.setdefault((a_, b_), []).append(c_)
    pats = []
    def dfs(pre):
        if len(pre) == k:
            pats.append(tuple(pre)); return
        for c_ in trip.get((pre[-2], pre[-1]), []):
            dfs(pre + [c_])
    for a_ in range(1 << k):
        for b_ in range(1 << k):
            if (a_, b_) in trip: dfs([a_, b_])
    stripes_k = stripe_patterns(k)
    def inner(p, d):   # interior after removing d layers, as tuple of tuples
        return tuple(tuple((p[r] >> c) & 1 for c in range(d, k - d)) for r in range(d, k - d))
    for d in (1, 2):
        got = {inner(p, d) for p in pats}
        ref = {tuple(tuple(r[d:k - d]) for r in s[d:k - d]) for s in stripes_k}
        print(f"3. k = {k}: {len(pats)} all-rotor patches; interior at depth {d} ({k - 2 * d}x{k - 2 * d}): "
              f"{len(got)} patterns, {len(got & ref)} are double stripes")
# 4, 5 ---------------------------------------------------------------------------------------------
D = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'logs/atlas_data.json'))
PAIR = [(i, j, t) for t in (0, 1) for j in (-1, 0, 1) for i in (-1, 0, 1)]
OLD, A1, A2 = set(D['allowed']['old']), set(D['allowed']['A1']), set(D['allowed']['A2'])
def mk(p):
    if p['kind'] == 'rect':
        H, W = len(p['x'][0]), len(p['x'][0][0])
        cells = [(i, j) for j in range(H) for i in range(W)]
        f = lambda i, j, t: p['x'][t][j % H][i % W]
        key = lambda i, j: (j % H) * W + (i % W)
    else:
        a, b, w = p['a'], p['b'], p['w']; Lw = len(w[0])
        g, x0 = next((1, x) for x in range(Lw * 50) if (b * x - 1) % a == 0) if a else (1, 0)
        cells = [(k_ * x0, (b * k_ * x0 - k_) // a) for k_ in range(Lw)]          # b i - a j = k
        f = lambda i, j, t: int(w[t][(b * i - a * j) % Lw])
        key = lambda i, j: (b * i - a * j) % Lw
    return cells, f, key
def cls(f, i, j):
    a0, a1 = f(i, j, 0), f(i, j, 1)
    return 'S' if a0 and a1 else 'D' if not (a0 or a1) else 'X' if a0 else 'Y'
for p in D['patterns']:
    cells, f, key = mk(p)
    assert len({key(i, j) for i, j in cells}) == len(cells)
    C = {key(i, j): cls(f, i, j) for i, j in cells}
    s, d, x, y = (sum(v == c for v in C.values()) for c in 'SDXY')
    gl_set = A1 | OLD if p['id'] != 'witness' else OLD
    mixed_all = mixed_glue = nglue = 0
    for i, j in cells:
        code = sum(f(i + di, j + dj, t) << n for n, (di, dj, t) in enumerate(PAIR))
        win = {cls(f, i + di, j + dj) for di in (-1, 0, 1) for dj in (-1, 0, 1)}
        mixed = bool(win & {'S', 'D'}) and bool(win & {'X', 'Y'})
        mixed_all += mixed
        if code not in gl_set:
            nglue += 1; mixed_glue += mixed
    line = f"4. {p['id']:8s} N={len(cells):3d} s={s:3d} d={d:3d} x={x:3d} y={y:3d}  windows mixing stator/dead with rotor: {mixed_all}/{len(cells)}"
    if nglue: line += f"; glue (one phase order, vs {'old list' if p['id'] == 'witness' else 'A1'}): {mixed_glue}/{nglue} mixed"
    print(line)
    if s > 0:
        Sl = [c for c in cells if C[key(*c)] == 'S']; Dk = sorted(k_ for k_, v in C.items() if v == 'D'); Di = {k_: n for n, k_ in enumerate(Dk)}
        for Rr in range(1, 12):
            rows_, cols_ = [], []
            for n, (i, j) in enumerate(Sl):
                for di in range(-Rr, Rr + 1):
                    for dj in range(-Rr, Rr + 1):
                        k_ = key(i + di, j + dj)
                        if k_ in Di: rows_.append(n); cols_.append(Di[k_])
            G = csr_matrix((np.ones(len(rows_)), (rows_, cols_)), shape=(len(Sl), len(Dk)))
            m = maximum_bipartite_matching(G, perm_type='column')
            if (m >= 0).sum() == len(Sl):
                print(f"5. {p['id']}: S ({len(Sl)}) matches into D ({len(Dk)}) within Chebyshev radius {Rr}"); break
