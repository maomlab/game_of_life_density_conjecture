"""Period-k LP with time-structured tables, without enumerating patterns (roadmap E8).

The entropy-smoothed dual (as in ext/smooth_gpu.py) needs sum over admissible patterns of
exp(beta * value).  Admissible patterns of the k-layer window are the closed walks of length k
in the layer graph (pk_maxplus.py), and with time-structured tables the value of a walk is a sum
of edge weights f(P, P').  So the sum is trace(E^k) with E = exp(beta f): k products of 512 x 512
matrices, differentiated by autograd.  L-BFGS with the continuation beta = 30 ... 10000; after
each stage the exact maximum over all walks is computed by max-plus powers, which gives a
(floating-point) upper bound for the period-k LP.
The matrix powers are computed in log space (log-sum-exp products) on the GPU, so nothing
underflows; float32 suffices because the errors scale with beta f and are divided by beta.
usage: python3 pk_smooth.py k"""
import sys
import time
import numpy as np
import torch
from pk_maxplus import layer_graph, weights, best_walks, K, CI

DEV = torch.device("mps")
NEGL = -1e9


def main(k):
    t0 = time.time()
    adj = layer_graph()
    mask = torch.tensor(adj, device=DEV)
    live = torch.tensor(((np.arange(512) >> CI[(0, 0)]) & 1) / k, dtype=torch.float32,
                        device=DEV)[:, None].expand(512, 512)
    Kt = [(torch.tensor(a, device=DEV), torch.tensor(b, device=DEV)) for a, b in K]

    def f_of(g):
        f = live.clone()
        for m, (k0, k1) in enumerate(Kt):
            gm = g[m * 4096:(m + 1) * 4096]
            f = f + gm[k1] - gm[k0]
        return f

    def logmm(A, B):
        return torch.logsumexp(A[:, :, None] + B[None, :, :], dim=1)

    def F(g, beta):
        M = torch.where(mask, beta * f_of(g), torch.full((), NEGL, device=DEV))
        X = M
        for _ in range(k - 1):
            X = logmm(X, M)
        return torch.logsumexp(torch.diagonal(X), 0) / beta

    g = torch.zeros(8192, dtype=torch.float32, device=DEV, requires_grad=True)
    best = (np.inf, None)
    for beta, it in zip((30, 100, 300, 1000, 3000, 10000), (500, 500, 500, 800, 800, 1200)):
        opt = torch.optim.LBFGS([g], lr=1.0, max_iter=it, history_size=30, tolerance_grad=1e-12,
                                tolerance_change=1e-14, line_search_fn="strong_wolfe")

        def closure():
            opt.zero_grad()
            v = F(g, beta)
            v.backward()
            return v
        opt.step(closure)
        gn = g.detach().cpu().numpy().astype(np.float64)
        vals, _ = best_walks(weights(gn, k, adj), k)
        ub = vals.max()
        if ub < best[0]:
            best = (ub, gn)
        print(f"  beta {beta}: F = {float(F(g, beta)):.6f}, max over walks {ub:.6f} "
              f"({time.time() - t0:.0f}s)", flush=True)
    print(f"k={k}: structured period-k LP <= {best[0]:.6f}")
    np.save(f"logs/pk_smooth_{k}.npy", best[1])


if __name__ == "__main__":
    main(int(sys.argv[1]))
