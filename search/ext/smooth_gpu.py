"""GPU (torch/MPS, float32) version of smooth_lp.Smooth: entropy-smoothed dual of the local LP.
Upper bounds are re-evaluated exactly in float64 on the CPU."""
import time
import numpy as np
import torch

class SmoothGPU:
    def __init__(self, val, terms, device="mps"):
        self.dev = torch.device(device)
        self.val64 = val
        self.terms64 = terms
        self.val = torch.tensor(val, dtype=torch.float32, device=self.dev)
        self.t = [(torch.tensor(i0, dtype=torch.int64, device=self.dev), torch.tensor(i1, dtype=torch.int64, device=self.dev), n) for (i0, i1, n) in terms]
        self.offs = np.cumsum([0] + [t[2] for t in terms]); self.nv = int(self.offs[-1])
    def v(self, x):
        v = self.val.clone()
        for k, (i0, i1, n) in enumerate(self.t):
            h = x[self.offs[k]:self.offs[k + 1]]
            v = v + h[i1] - h[i0]
        return v
    def v64(self, x):
        v = self.val64.copy()
        for k, (i0, i1, n) in enumerate(self.terms64):
            h = x[self.offs[k]:self.offs[k + 1]]
            v += h[i1] - h[i0]
        return v
    def solve(self, betas=(30, 100, 300, 1000, 3000, 10000), iters=(1500, 1500, 1500, 2000, 2000, 3000), x0=None, verbose=True, lr=1.0):
        x = torch.zeros(self.nv, dtype=torch.float32, device=self.dev, requires_grad=True)
        if x0 is not None:
            with torch.no_grad(): x.copy_(torch.tensor(x0, dtype=torch.float32))
        t0 = time.time(); best = (np.inf, None)
        for beta, it in zip(betas, iters):
            opt = torch.optim.LBFGS([x], lr=lr, max_iter=it, history_size=30, tolerance_grad=1e-12,
                                    tolerance_change=1e-14, line_search_fn="strong_wolfe")
            def closure():
                opt.zero_grad()
                F = torch.logsumexp(beta * self.v(x), 0) / beta
                F.backward()
                return F
            F = opt.step(closure)
            xc = x.detach().cpu().numpy().astype(np.float64)
            v = self.v64(xc); ub = v.max()
            e = np.exp(beta * (v - ub)); pi = e / e.sum(); lb = float((pi * self.val64).sum())
            if ub < best[0]: best = (ub, xc)
            if verbose:
                print(f"  beta {beta}: F={float(F):.6f} upper={ub:.6f} E_pi f={lb:.6f} ({time.time()-t0:.0f}s)", flush=True)
        return best
