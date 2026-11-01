"""Same as strip.py (exact test for period-p orbits with y-period w of density > 1/2), but the
transition triples (A,B,C) are generated row by row with pruning, for larger columns."""
import sys, time
import numpy as np

def gen_edges(w, p, chunk=1 << 18):
    nb = w * p; S = 1 << nb
    def row(X, j):          # p bits of row j (mod w) of column X, as p separate arrays
        j %= w
        return [(X >> (t * w + j)) & 1 for t in range(p)]
    def check(A, B, C, j):  # all phases of cell j of B
        ok = np.ones(len(A), dtype=bool)
        for t in range(p):
            cnt = np.zeros(len(A), dtype=np.int8)
            for dj in (-1, 0, 1):
                jj = (j + dj) % w
                cnt += ((A >> (t * w + jj)) & 1).astype(np.int8)
                cnt += ((C >> (t * w + jj)) & 1).astype(np.int8)
                if dj:
                    cnt += ((B >> (t * w + jj)) & 1).astype(np.int8)
            cur = ((B >> (t * w + j)) & 1).astype(np.int8)
            nxt = ((B >> (((t + 1) % p) * w + j)) & 1).astype(bool)
            ok &= (((cnt == 3) | ((cur == 1) & (cnt == 2))) == nxt)
        return ok
    rowvals = np.arange(1 << p, dtype=np.int64)
    def deposit(C, r, v):   # put p bits v into row r of C
        out = C.copy()
        for t in range(p):
            out |= ((v >> t) & 1) << (t * w + r)
        return out
    src_all, dst_all = [], []
    for s0 in range(0, S * S, chunk):
        AB = np.arange(s0, min(S * S, s0 + chunk), dtype=np.int64)
        A = AB >> nb; B = AB & (S - 1); C = np.zeros(len(AB), dtype=np.int64)
        for r in range(w):
            k = len(A)
            A = np.repeat(A, 1 << p); B = np.repeat(B, 1 << p)
            C = deposit(np.repeat(C, 1 << p), r, np.tile(rowvals, k))
            if r >= 2:
                ok = check(A, B, C, r - 1)
                A, B, C = A[ok], B[ok], C[ok]
        for j in ([0, w - 1] if w > 1 else [0]):
            ok = check(A, B, C, j)
            A, B, C = A[ok], B[ok], C[ok]
        src_all.append((A << nb) | B); dst_all.append((B << nb) | C)
    return np.concatenate(src_all), np.concatenate(dst_all)

def main(w, p):
    t0 = time.time()
    nb = w * p; S = 1 << nb
    src, dst = gen_edges(w, p)
    print(f"w={w} p={p}: {S*S} states, {len(src)} edges ({time.time()-t0:.0f}s)", flush=True)
    # restrict to the subgraph that can lie on cycles: iterate removal of sources/sinks
    nodes, inv = np.unique(np.concatenate([src, dst]), return_inverse=True)
    s = inv[:len(src)]; d = inv[len(src):]
    n = len(nodes)
    alive = np.ones(n, dtype=bool)
    while True:
        m = alive[s] & alive[d]
        ho = np.zeros(n, dtype=bool); ho[s[m]] = True
        hi = np.zeros(n, dtype=bool); hi[d[m]] = True
        new = alive & ho & hi
        if new.sum() == alive.sum(): break
        alive = new
    m = alive[s] & alive[d]; s, d = s[m], d[m]
    pop = np.array([bin(int(c)).count('1') for c in range(S)], dtype=np.int64)
    wgt = pop[nodes[s] & (S - 1)]
    print(f"  cycle-capable subgraph: {alive.sum()} states, {len(s)} edges", flush=True)
    if len(s) == 0:
        print(f"RESULT w={w} p={p}: no cycles"); return
    c = 2 * wgt - p * w
    order = np.argsort(s, kind='stable'); s, d, c = s[order], d[order], c[order]
    us, starts = np.unique(s, return_index=True)
    V = np.zeros(n, dtype=np.int64)
    bound = int(alive.sum()) * int(np.abs(c).max() + 1)
    res = None
    for it in range(1, 10 ** 7):
        mx = np.maximum.reduceat(c + V[d], starts)
        Vn = V.copy(); Vn[us] = np.maximum(0, mx)
        if Vn.max() > bound: res = 'POSITIVE CYCLE: density > 1/2 exists'; break
        if np.array_equal(Vn, V): res = 'no cycle with density > 1/2'; break
        V = Vn
    # zero-weight cycles (density exactly 1/2) exist iff some state with V... (report count of states with c-tight successors is skipped)
    print(f"RESULT w={w} p={p}: {res} (iterations {it}, {time.time()-t0:.0f}s)", flush=True)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
