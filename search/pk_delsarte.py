"""Temporal Delsarte bounds for oscillators of odd period p (exploration; LP level, not Lean).

The densest configurations (still lifes) are static, so a penalty on temporal frequencies other
than 0 can be tight at the optimum.  For a period-p oscillator the time series of a cell has its
spectrum on the frequencies k/p; with S_k = |x^(k)|^2 / p^2 (so S_0 = mean^2) the activity is
sum_k 2(1 - cos 2 pi k/p) S_k.  Period-2 behaviour, the obstruction for local certificates, can
only appear at the frequencies nearest 1/2, +-(p-1)/(2p).  We look for the smallest lambda with

    density <= 1/2 + lambda * penalty      for every period-p oscillator,

certified on 3 x 3 blocks by the time-structured period-p LP of pk_smooth.py (closed walks of
length p in the layer graph, entropy-smoothed dual on the GPU, exact max over walks by max-plus
powers).  Penalties:
  act   the activity (weight 2(1 - cos 2 pi w): every frequency);
  near  S_near = S_{(p-1)/2} + S_{-(p-1)/2}, the spectral mass at the two frequencies nearest 1/2
        (needs lags up to (p-1)/2 in time: the layer graph is augmented by the origin's last
        (p-3)/2 states).
For p prime, x^(k) = 0 for one k != 0 forces x constant (a vanishing sum of p-th roots of unity
with 0/1 coefficients is empty or complete), so a large enough lambda * S_near reduces the
problem to still lifes; for composite p it reduces to the periods d | p with x^((p-1)/2) = 0.
  s<k> S_k + S_{-k} for a given k (s1: the frequencies +-1/p, farthest from 1/2 for p >= 5).
usage: python3 pk_delsarte.py p act|near|s<k> [lam_lo lam_hi]   (bisection for the smallest lambda)"""
import sys
import time
import math
import numpy as np
import torch
from pk_maxplus import layer_graph, K, CI

DEV = torch.device("mps")
NEGL = -1e9
TOL = 1.5e-4          # smoothing error of the upper bound at the optimum (period 3: 0.500112)


def setup(p, pen):
    if pen == "near":
        pen = f"s{(p - 1) // 2}"
    L = (p - 3) // 2 if pen.startswith("s") else 0
    H = 1 << L
    N = 512 * H
    adj = layer_graph()
    o = (np.arange(512) >> CI[(0, 0)]) & 1
    # augmented node (P, h): h holds the origin's states x_{t-L} .. x_{t-1} (bit i = x_{t-L+i})
    Pn = np.repeat(np.arange(512), H)          # node index n = P * H + h
    hn = np.tile(np.arange(H), 512)
    hnext = (hn >> 1) | (o[Pn] << (L - 1)) if L > 0 else hn
    mask = adj[Pn][:, Pn] & (hn[None, :] == hnext[:, None])
    dens = np.broadcast_to((o[Pn] / p)[:, None], (N, N)).copy()
    xt, xt1 = o[Pn][:, None], o[Pn][None, :]
    if pen == "act":
        penal = (xt != xt1).astype(np.float64) / p
    else:
        k0 = int(pen[1:])
        # S_near = (2/p^2) sum_t [x_t + 2 sum_{tau=1}^{(p-1)/2} cos(2 pi k0 tau / p) x_t x_{t+tau}];
        # the edge t -> t+1 carries x_t and the products x_{t+1} x_{t+1-tau}
        acc = np.broadcast_to(xt, (N, N)).astype(np.float64).copy()
        for tau in range(1, (p - 1) // 2 + 1):
            c = math.cos(2 * math.pi * k0 * tau / p)
            if tau == 1:
                prev = np.broadcast_to(xt, (N, N))
            else:                                  # x_{t+1-tau} = bit L - tau + 1 of h_t
                prev = np.broadcast_to(((hn >> (L - tau + 1)) & 1)[:, None], (N, N))
            acc += 2 * c * xt1 * prev
        penal = 2 * acc / p ** 2
    # slice keys of the time-structured tables, on the augmented nodes
    Ks = [(a[Pn][:, Pn], b[Pn][:, Pn]) for a, b in K]
    return N, mask, dens, penal, Ks


class LogMM(torch.autograd.Function):
    """C = log(exp A @ exp B), computed and differentiated in row chunks (nothing large is kept)"""

    @staticmethod
    def forward(ctx, A, B, chunk):
        C = torch.cat([torch.logsumexp(A[r:r + chunk, :, None] + B[None, :, :], dim=1)
                       for r in range(0, A.shape[0], chunk)])
        ctx.save_for_backward(A, B, C)
        ctx.chunk = chunk
        return C

    @staticmethod
    def backward(ctx, G):
        A, B, C = ctx.saved_tensors
        gA = torch.empty_like(A)
        gB = torch.zeros_like(B)
        for r in range(0, A.shape[0], ctx.chunk):
            T = torch.exp(A[r:r + ctx.chunk, :, None] + B[None, :, :] - C[r:r + ctx.chunk, None, :])
            T = T * G[r:r + ctx.chunk, None, :]
            gA[r:r + ctx.chunk] = T.sum(2)
            gB += T.sum(0)
        return gA, gB, None


class Solver:
    def __init__(self, p, pen):
        self.p = p
        N, mask, dens, penal, Ks = setup(p, pen)
        self.N = N
        self.mask = torch.tensor(mask, device=DEV)
        self.dens = torch.tensor(dens, dtype=torch.float32, device=DEV)
        self.pen = torch.tensor(penal, dtype=torch.float32, device=DEV)
        self.Ks = [(torch.tensor(a, device=DEV), torch.tensor(b, device=DEV)) for a, b in Ks]
        self.g = torch.zeros(8192, dtype=torch.float32, device=DEV)
        self.chunk = max(1, (1 << 27) // (N * N))

    def f_of(self, g, lam):
        f = self.dens - lam * self.pen
        for m, (k0, k1) in enumerate(self.Ks):
            gm = g[m * 4096:(m + 1) * 4096]
            f = f + gm[k1] - gm[k0]
        return f

    def logmm(self, A, B):
        return LogMM.apply(A, B, self.chunk)

    def maxmm(self, A, B):
        return torch.cat([(A[r:r + self.chunk, :, None] + B[None, :, :]).amax(dim=1)
                          for r in range(0, A.shape[0], self.chunk)])

    def F(self, g, lam, beta):
        M = torch.where(self.mask, beta * self.f_of(g, lam), torch.full((), NEGL, device=DEV))
        X = M
        for _ in range(self.p - 1):
            X = self.logmm(X, M)
        return torch.logsumexp(torch.diagonal(X), 0) / beta

    def maxwalk(self, g, lam):
        with torch.no_grad():
            M = torch.where(self.mask, self.f_of(g, lam), torch.full((), NEGL, device=DEV))
            X = M
            for _ in range(self.p - 1):
                X = self.maxmm(X, M)
            return float(torch.diagonal(X).max())

    def solve(self, lam, stages=((100, 300), (1000, 500), (10000, 800))):
        g = self.g.clone().requires_grad_(True)
        best = (np.inf, None)
        for beta, it in stages:
            opt = torch.optim.LBFGS([g], lr=1.0, max_iter=it, history_size=30,
                                    tolerance_grad=1e-12, tolerance_change=1e-14,
                                    line_search_fn="strong_wolfe")

            def closure():
                opt.zero_grad()
                v = self.F(g, lam, beta)
                v.backward()
                return v
            opt.step(closure)
            ub = self.maxwalk(g.detach(), lam)
            if ub < best[0]:
                best = (ub, g.detach().clone())
        self.g = best[1]
        return best[0]


def main(p, pen, lo, hi, steps=9):
    t0 = time.time()
    S = Solver(p, pen)
    try:                       # warm start from the unpenalized structured solution
        S.g = torch.tensor(np.load(f"logs/pk_smooth_{p}.npy"), dtype=torch.float32, device=DEV)
    except FileNotFoundError:
        pass
    print(f"p={p} penalty={pen}: {S.N} nodes", flush=True)
    if lo <= 0:
        ub = S.solve(0.0)
        print(f"  lambda=0: LP <= {ub:.6f} ({time.time() - t0:.0f}s)", flush=True)
        if ub <= 0.5 + TOL and lo >= 0:
            print("  already 1/2 without penalty"); return
    vals = {}
    for _ in range(steps):
        mid = (lo + hi) / 2
        ub = S.solve(mid)
        vals[mid] = ub
        ok = ub <= 0.5 + TOL
        print(f"  lambda={mid:+.5f}: LP <= {ub:.6f} {'(<= 1/2)' if ok else ''} "
              f"({time.time() - t0:.0f}s)", flush=True)
        if ok:
            hi = mid
        else:
            lo = mid
    print(f"p={p} {pen}: smallest lambda with density <= 1/2 + lambda*{pen}: about {hi:.4f} "
          f"(bracket [{lo:.4f}, {hi:.4f}])")


if __name__ == "__main__":
    p, pen = int(sys.argv[1]), sys.argv[2]
    lo = float(sys.argv[3]) if len(sys.argv) > 3 else 0.0
    hi = float(sys.argv[4]) if len(sys.argv) > 4 else 0.1
    steps = int(sys.argv[5]) if len(sys.argv) > 5 else 9
    main(p, pen, lo, hi, steps)
