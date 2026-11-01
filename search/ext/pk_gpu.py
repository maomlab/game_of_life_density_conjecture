"""Period-k LP (roadmap E8) on k layers of a w x h block, with every reference taken modulo the
time shift (0, 0, k), solved by the entropy-smoothed dual on the GPU (smooth_gpu.py).  The
objective is the time average of the origin column, so only the spatial transfers e1, e2 are
needed.  Patterns are enumerated in chunks.  Upper bounds are max_P v_P(h) in float64 (not
verified).  usage: python3 ext/pk_gpu.py a b k w h   (run from search/; (a, b) = (0, 0) for period k)"""
import sys
import time
import numpy as np
sys.path.insert(0, ".")
from st_twist import st_window, rep
from smooth_gpu import SmoothGPU


def admissible_chunked(W, cons, chunk=1 << 22):
    idx = {q: n for n, q in enumerate(W)}
    out = []
    for start in range(0, 1 << len(W), chunk):
        P = np.arange(start, min(start + chunk, 1 << len(W)), dtype=np.int64)
        bit = lambda k: (P >> k) & 1
        ok = np.ones(len(P), dtype=bool)
        for (b, vis, ivp, tgt) in cons:
            cnt = sum(bit(idx[q]) for q in ivp)
            cur, nxt = bit(idx[b]), bit(idx[tgt])
            good = np.zeros(len(P), dtype=bool)
            for e in range(8 - len(vis) + 1):
                c = cnt + e
                good |= np.where(cur == 1, (c == 2) | (c == 3), c == 3).astype(np.int64) == nxt
            ok &= good
        out.append(P[ok])
    return np.concatenate(out)


def keys(P, idx, pts, d, S):
    out = np.zeros(len(P), dtype=np.int64)
    for n, q in enumerate(pts):
        out |= ((P >> idx[rep((q[0] + d[0], q[1] + d[1], q[2] + d[2]), S)]) & 1) << n
    return out


if __name__ == "__main__":
    a, b, k, w, h = map(int, sys.argv[1:6])
    S = (a, b, k)
    t0 = time.time()
    W, cons, terms = st_window(S, w, h)
    terms = [(d, pts) for d, pts in terms if d != (0, 0, 1)]
    idx = {q: n for n, q in enumerate(W)}
    pats = admissible_chunked(W, cons)
    val = sum(((pats >> idx[(0, 0, t)]) & 1) for t in range(k)).astype(np.float64) / k
    T = [(keys(pats, idx, pts, (0, 0, 0), S), keys(pats, idx, pts, d, S), 1 << len(pts))
         for d, pts in terms]
    print(f"S={S} {w}x{h}x{k} |W|={len(W)} cons={len(cons)} patterns={len(pats)} "
          f"vars={sum(t[2] for t in T)} ({time.time() - t0:.0f}s)", flush=True)
    ub, x = SmoothGPU(val, T).solve()
    print(f"S={S} {w}x{h}x{k}: upper bound {ub:.6f}", flush=True)
    np.save(f"ext/pk_{a}_{b}_{k}_{w}{h}.npy", x)
