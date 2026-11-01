"""Period-k LP with time-structured transfer tables (roadmap E8): the e1 (e2) table is a sum over
t of one table g on a slice of two consecutive layers (t, t+1 mod k) of the 3 x 3 block, minus a
column (row).  Such tables have 2^12 entries for every k, so if they suffice for k = 3 the same
form can be tried for k = 5 with a dynamic program over time instead of pattern enumeration.
Objective: time average of the origin column.  Entropy-smoothed dual on the GPU (as smooth_gpu.py).
usage: python3 ext/pk_struct_gpu.py k   (run from search/)"""
import sys
import time
import numpy as np
import torch
sys.path.insert(0, ".")
from st_twist import st_window
from pk_gpu import admissible_chunked

k = int(sys.argv[1])
S = (0, 0, k)
W, cons, _ = st_window(S, 3, 3)
idx = {q: n for n, q in enumerate(W)}
t0 = time.time()
pats = admissible_chunked(W, cons)
val = sum(((pats >> idx[(0, 0, t)]) & 1) for t in range(k)).astype(np.float64) / k
N = len(pats)


def slice_keys(cells, t, shift):
    """key of the cells (i, j) at layers t and t+1 (mod k), translated by shift (i, j)"""
    out = np.zeros(N, dtype=np.int64)
    n = 0
    for dt in (0, 1):
        for (i, j) in cells:
            q = (i + shift[0], j + shift[1], (t + dt) % k)
            out |= ((pats >> idx[q]) & 1) << n
            n += 1
    return out


blocks = []
for d, cells in (((1, 0), [(i, j) for i in (-1, 0) for j in (-1, 0, 1)]),
                 ((0, 1), [(i, j) for i in (-1, 0, 1) for j in (-1, 0)])):
    i0 = np.stack([slice_keys(cells, t, (0, 0)) for t in range(k)])
    i1 = np.stack([slice_keys(cells, t, d) for t in range(k)])
    blocks.append((i0, i1))
print(f"k={k}: patterns={N}, vars={2 * 4096} ({time.time() - t0:.0f}s)", flush=True)

dev = torch.device("mps")
V = torch.tensor(val, dtype=torch.float32, device=dev)
B = [(torch.tensor(a, device=dev), torch.tensor(b, device=dev)) for a, b in blocks]


def v_of(x):
    v = V.clone()
    for m, (a, b) in enumerate(B):
        g = x[m * 4096:(m + 1) * 4096]
        v = v + (g[b] - g[a]).sum(0)
    return v


def v64(xc):
    v = val.copy()
    for m, (a, b) in enumerate(blocks):
        g = xc[m * 4096:(m + 1) * 4096]
        v += (g[b] - g[a]).sum(0)
    return v


x = torch.zeros(2 * 4096, dtype=torch.float32, device=dev, requires_grad=True)
best = np.inf
for beta, it in zip((30, 100, 300, 1000, 3000, 10000), (1500, 1500, 1500, 2000, 2000, 3000)):
    opt = torch.optim.LBFGS([x], lr=1.0, max_iter=it, history_size=30, tolerance_grad=1e-12,
                            tolerance_change=1e-14, line_search_fn="strong_wolfe")

    def closure():
        opt.zero_grad()
        F = torch.logsumexp(beta * v_of(x), 0) / beta
        F.backward()
        return F
    opt.step(closure)
    ub = v64(x.detach().cpu().numpy().astype(np.float64)).max()
    best = min(best, ub)
    print(f"  beta {beta}: upper {ub:.6f} ({time.time() - t0:.0f}s)", flush=True)
print(f"k={k} structured tables: upper bound {best:.6f}")
