"""Local translation-invariant LP relaxation for space-time Life orbits.
Window W = [0,a) x [0,b) x [0,T); cell (i,j,s) has bit index s*a*b + j*a + i.
Constraint (exact): for each (i,j,s), s+1<T, with full 3x3 neighbourhood inside the window,
   P(i,j,s+1) = B3/S23(P(i,j,s), count of live neighbours at layer s).
Optionally (partial=True) also every valid implication for boundary cells:
   live at s+1  =>  visible count <= 3,  and  (vis + hidden >= 2 if alive at s, >= 3 if dead at s)."""
import sys, time, itertools
METHOD = "highs-ipm"
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

def enum(a, b, T, partial):
    A = a * b
    cells = [(i, j) for j in range(b) for i in range(a)]
    def nb(i, j):
        vis = [(i + di) + (j + dj) * a for di in (-1, 0, 1) for dj in (-1, 0, 1)
               if (di, dj) != (0, 0) and 0 <= i + di < a and 0 <= j + dj < b]
        return vis, 8 - len(vis)
    NB = [nb(i, j) for (i, j) in cells]
    # successor sets: for a layer bitmask L, list of allowed next-layer masks
    def nexts(L):
        choices = []
        for k, (i, j) in enumerate(cells):
            vis, hid = NB[k]
            cnt = sum((L >> v) & 1 for v in vis)
            alive = (L >> k) & 1
            if hid == 0:
                nxt = 1 if (cnt == 3 or (alive and cnt == 2)) else 0
                choices.append([nxt])
            elif partial:
                opts = [0]
                lo = 2 if alive else 3
                if cnt <= 3 and cnt + hid >= lo:
                    opts.append(1)
                # can it be dead? dead unless rule forces live: forced live iff count surely 3 (or 2/3 if alive)
                # count range [cnt, cnt+hid]; dead possible iff some count in range gives dead
                rng = range(cnt, cnt + hid + 1)
                if not any((c == 3 or (alive and c == 2)) is False for c in rng):
                    opts.remove(0)
                choices.append(opts)
            else:
                choices.append([0, 1])
        res = []
        for combo in itertools.product(*choices):
            m = 0
            for k, v in enumerate(combo):
                m |= v << k
            res.append(m)
        return res
    layers = [[L] for L in range(1 << A)]
    pats = [L for L in range(1 << A)]
    cache = {}
    cur = [(L, L) for L in range(1 << A)]  # (full pattern, last layer)
    for s in range(1, T):
        new = []
        for full, last in cur:
            if last not in cache:
                cache[last] = nexts(last)
            for nl in cache[last]:
                new.append((full | (nl << (s * A)), nl))
        cur = new
    return np.array([f for f, _ in cur], dtype=np.int64)

def gather(pats, positions):
    """map each pattern to integer formed from bits at given positions"""
    out = np.zeros(len(pats), dtype=np.int64)
    for k, p in enumerate(positions):
        out |= ((pats >> p) & 1) << k
    return out

def solve(a, b, T, partial=False):
    t0 = time.time()
    pats = enum(a, b, T, partial)
    N = len(pats)
    A = a * b
    def pos(i, j, s): return s * A + j * a + i
    cons = []
    # x-stationarity
    Wx0 = [pos(i, j, s) for s in range(T) for j in range(b) for i in range(a - 1)]
    Wx1 = [pos(i + 1, j, s) for s in range(T) for j in range(b) for i in range(a - 1)]
    Wy0 = [pos(i, j, s) for s in range(T) for j in range(b - 1) for i in range(a)]
    Wy1 = [pos(i, j + 1, s) for s in range(T) for j in range(b - 1) for i in range(a)]
    Wt0 = [pos(i, j, s) for s in range(T - 1) for j in range(b) for i in range(a)]
    Wt1 = [pos(i, j, s + 1) for s in range(T - 1) for j in range(b) for i in range(a)]
    blocks = []
    nrows = 0
    for (W0, W1) in ((Wx0, Wx1), (Wy0, Wy1), (Wt0, Wt1)):
        k0 = gather(pats, W0); k1 = gather(pats, W1)
        keys, inv = np.unique(np.concatenate([k0, k1]), return_inverse=True)
        i0 = inv[:N]; i1 = inv[N:]
        r = np.concatenate([i0, i1]) + nrows
        c = np.concatenate([np.arange(N), np.arange(N)])
        v = np.concatenate([np.ones(N), -np.ones(N)])
        blocks.append((r, c, v))
        nrows += len(keys)
    r = np.concatenate([x[0] for x in blocks]); c = np.concatenate([x[1] for x in blocks]); v = np.concatenate([x[2] for x in blocks])
    Aeq = sp.csr_matrix((v, (r, c)), shape=(nrows, N))
    Aeq.sum_duplicates()
    Aeq = sp.vstack([Aeq, sp.csr_matrix(np.ones((1, N)))]).tocsr()
    beq = np.zeros(nrows + 1); beq[-1] = 1
    dens = np.zeros(N)
    for p in range(a * b * T):
        dens += (pats >> p) & 1
    dens /= a * b * T
    res = linprog(-dens, A_eq=Aeq, b_eq=beq, bounds=(0, None), method=METHOD, options={'disp': False})
    print(f"a={a} b={b} T={T} partial={partial} patterns={N} rows={nrows+1} LP={-res.fun:.6f} time={time.time()-t0:.1f}s", flush=True)
    return -res.fun

if __name__ == "__main__":
    for (a, b, T) in [(3, 3, 2)]:
        solve(a, b, T, False)
        solve(a, b, T, True)
