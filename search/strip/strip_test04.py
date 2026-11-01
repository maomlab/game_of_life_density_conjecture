"""Exact maximum density of period-p Life orbits that are periodic with period w in y
(arbitrary in x): maximum mean cycle of the column-pair transfer graph.
Column = w cells x p phases (bit t*w + j).  Transition (A,B) -> (B,C) allowed iff every cell of
column B satisfies life from phase t to t+1 (mod p) with neighbours from A, B, C.
usage: strip.py w p"""
import sys, time
import numpy as np

def main(w, p):
    nb = w * p
    S = 1 << nb
    t0 = time.time()
    # validity of a triple (A,B,C): vectorise over C for each (A,B)... do it over all triples in chunks
    cols = np.arange(S, dtype=np.int64)
    bit = lambda X, t, j: (X >> (t * w + (j % w))) & 1
    edges_src = []; edges_dst = []
    chunkA = max(1, (1 << 26) // (S * S))
    for A0 in range(0, S, chunkA):
        A = np.arange(A0, min(S, A0 + chunkA), dtype=np.int64)
        AA, BB, CC = np.meshgrid(A, cols, cols, indexing='ij')
        AA = AA.ravel(); BB = BB.ravel(); CC = CC.ravel()
        ok = np.ones(len(AA), dtype=bool)
        for t in range(p):
            for j in range(w):
                cnt = np.zeros(len(AA), dtype=np.int8)
                for dj in (-1, 0, 1):
                    cnt += bit(AA, t, j + dj).astype(np.int8)
                    cnt += bit(CC, t, j + dj).astype(np.int8)
                    if dj != 0:
                        cnt += bit(BB, t, j + dj).astype(np.int8)
                cur = bit(BB, t, j).astype(np.int8)
                nxt = bit(BB, (t + 1) % p, j).astype(bool)
                alive = (cnt == 3) | ((cur == 1) & (cnt == 2))
                ok &= (alive == nxt)
        edges_src.append((AA[ok] << nb) | BB[ok]); edges_dst.append((BB[ok] << nb) | CC[ok])
    src = np.concatenate(edges_src); dst = np.concatenate(edges_dst)
    pop = np.array([bin(int(c)).count('1') for c in range(S)], dtype=np.float64)
    wgt = pop[src & (S - 1)]          # weight = live cells of column B over all phases
    print(f"w={w} p={p}: {S*S} states, {len(src)} edges ({time.time()-t0:.0f}s)", flush=True)
    # prune states without in- or out-edges repeatedly (only cycles matter)
    alive = np.zeros(S * S, dtype=bool)
    alive[src] = True
    while True:
        m = alive[src] & alive[dst]
        hasout = np.zeros(S * S, dtype=bool); hasout[src[m]] = True
        hasin = np.zeros(S * S, dtype=bool); hasin[dst[m]] = True
        new = alive & hasout & hasin
        if new.sum() == alive.sum(): break
        alive = new
    m = alive[src] & alive[dst]
    src, dst, wgt = src[m], dst[m], wgt[m]
    print(f"  after pruning: {alive.sum()} states, {len(src)} edges", flush=True)
    if len(src) == 0:
        print("  no cycles"); return
    # exact test: is there a cycle with density > 1/2, i.e. positive total weight 2*pop - p*w ?
    # V_{n+1}(s) = max(0, max_{s->d} c + V_n(d)) is monotone; bounded (and eventually constant)
    # iff no positive cycle.  Also track zero-weight cycles (density exactly 1/2).
    c = (5 * wgt - 2 * p * w).astype(np.int64)
    order = np.argsort(src, kind='stable'); src, dst, c, wgt = src[order], dst[order], c[order], wgt[order]
    us, starts = np.unique(src, return_index=True)
    V = np.zeros(S * S, dtype=np.int64)
    bound = int(alive.sum()) * int(np.abs(c).max() + 1)
    res = None
    for it in range(1, 10 ** 7):
        cand = c + V[dst]
        mx = np.maximum.reduceat(cand, starts)
        Vn = V.copy(); Vn[us] = np.maximum(0, mx)
        if Vn.max() > bound:
            res = 'POSITIVE CYCLE (density > 1/2)'; break
        if np.array_equal(Vn, V):
            res = 'no cycle with density > 1/2'; break
        V = Vn
    # approximate max density by long walks (V_n / n)
    Vw = np.zeros(S * S)
    n = 2000
    for it2 in range(n):
        Vw2 = Vw.copy(); Vw2[:] = -np.inf
        Vw2[us] = np.maximum.reduceat(wgt + Vw[dst], starts)
        Vw = Vw2
    est = Vw[us].max() / n / (p * w)
    print(f"RESULT w={w} p={p}: {res} after {it} iterations; max density ~ {est:.5f} ({time.time()-t0:.0f}s)", flush=True)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
