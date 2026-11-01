"""Smoothed solver for the automaton strip LP of strip_lp.py, without an LP solver.

For a fixed transfer table g, the certificate value is the maximum mean weight of a cycle in the
product graph (two strip rows, automaton state left, automaton state right), with edge weight
w_e = dens_e + g[iR_e] - g[iL_e]; the potentials of strip_lp.py are its dual.  We minimize
    F_beta(g) = (1/beta) log rho(M_beta(g)),   M_beta[s, s'] = sum_{e: s -> s'} exp(beta w_e),
which is >= the maximum cycle mean for every g.  The gradient is the edge distribution
pi_e = M_e u_s v_s' / (rho u.v) of the tilted Markov chain (u, v the Perron vectors).  The value
reported is the Collatz-Wielandt bound (1/beta) log max_s (M v)_s / v_s, a rigorous upper bound on
the maximum cycle mean (up to floating point).
usage: python3 strip_smooth.py AUTOMATON [args]   (as strip_lp.py)"""
import sys
import time
import numpy as np
import torch
import strip_lp
from strip_lp import build, Trivial, Memory, LastSeen, FEATURES

DEV = torch.device('mps') if (torch.backends.mps.is_available() and '--gpu' in sys.argv) else torch.device('cpu')
DT = torch.float32 if DEV.type == 'mps' else torch.float64


def prune(S, D, GL, GR, DN):
    alive = np.ones(len(S), dtype=bool)
    while True:
        st_in = np.zeros(S.max() + D.max() + 2, dtype=bool); st_in[D[alive]] = True
        st_out = np.zeros_like(st_in); st_out[S[alive]] = True
        new = alive & st_in[S] & st_out[D]
        if new.sum() == alive.sum():
            break
        alive = new
    S, D, GL, GR, DN = S[alive], D[alive], GL[alive], GR[alive], DN[alive]
    st, inv = np.unique(np.concatenate([S, D]), return_inverse=True)
    gu, ginv = np.unique(np.concatenate([GL, GR]), return_inverse=True)
    n = len(S)
    return inv[:n], inv[n:], ginv[:n], ginv[n:], DN, len(st), len(gu)


class StripSmooth:
    def __init__(self, s, d, iL, iR, dens, nS, nG):
        t = lambda a, dt=torch.int64: torch.as_tensor(a, dtype=dt, device=DEV)
        self.s, self.d, self.iL, self.iR = t(s), t(d), t(iL), t(iR)
        self.dens = t(dens, DT)
        self.nS, self.nG = nS, nG
        self.v = torch.ones(nS, dtype=DT, device=DEV) / nS
        self.u = torch.ones(nS, dtype=DT, device=DEV) / nS

    def weights(self, g):
        return self.dens + g[self.iR] - g[self.iL]

    def matvec(self, me, x):            # (M x)_s = sum_e me_e x_{d_e}
        return torch.zeros(self.nS, dtype=DT, device=DEV).index_add_(0, self.s, me * x[self.d])

    def rmatvec(self, me, y):           # (M^T y)_t = sum_e me_e y_{s_e}
        return torch.zeros(self.nS, dtype=DT, device=DEV).index_add_(0, self.d, me * y[self.s])

    def evaluate(self, g, beta, iters=300):
        w = self.weights(g)
        wmax = w.max()
        me = torch.exp(beta * (w - wmax))
        v, u = self.v, self.u
        for _ in range(iters):
            v = self.matvec(me, v); v = v / v.sum()
            u = self.rmatvec(me, u); u = u / u.sum()
        self.v, self.u = v, u
        Mv = self.matvec(me, v)
        rho = (u @ Mv) / (u @ v)
        cw = torch.max(Mv / torch.clamp(v, min=1e-300))   # Collatz-Wielandt upper bound on rho
        F = wmax + torch.log(rho) / beta
        upper = wmax + torch.log(cw) / beta
        pi = me * u[self.s] * v[self.d] / (u @ Mv)
        grad = torch.zeros(self.nG, dtype=DT, device=DEV)
        grad.index_add_(0, self.iR, pi); grad.index_add_(0, self.iL, -pi)
        return F.item(), upper.item(), grad, (pi * self.dens).sum().item()

    def solve(self, betas=(30, 100, 300, 1000, 3000, 10000), steps=200):
        g = torch.zeros(self.nG, dtype=DT, device=DEV, requires_grad=False)
        t0 = time.time()
        best = float('inf')
        for beta in betas:
            # gradient descent with Adam-like normalisation on the convex function F_beta
            m = torch.zeros_like(g); vv = torch.zeros_like(g)
            lr = 0.5 / beta ** 0.5
            for it in range(steps):
                F, up, grad, ed = self.evaluate(g, beta, iters=60)
                best = min(best, up)
                m = 0.9 * m + 0.1 * grad; vv = 0.999 * vv + 0.001 * grad * grad
                g = g - lr * m / (torch.sqrt(vv / (1 - 0.999 ** (it + 1))) + 1e-12)
            F, up, grad, ed = self.evaluate(g, beta, iters=300)
            best = min(best, up)
            print(f"  beta {beta}: F={F:.6f} upper={up:.6f} best={best:.6f} E_pi dens={ed:.6f} "
                  f"({time.time() - t0:.0f}s)", flush=True)
        return best, g


def automaton_from_args(argv):
    kind = argv[1]
    if kind == 'trivial':
        return Trivial()
    if kind == 'memory':
        f, F = FEATURES[argv[3]]
        return Memory(int(argv[2]), f, F)
    if kind == 'lastseen':
        f, F = FEATURES[argv[2]]
        return LastSeen(f, F)
    raise ValueError(kind)


if __name__ == '__main__':
    aut = automaton_from_args(sys.argv)
    t0 = time.time()
    s, d, iL, iR, dens, nS, nG = prune(*build(aut)[:5])
    print(f"{' '.join(sys.argv[1:])}: Q={aut.Q}, states {nS}, edges {len(s)}, table {nG} "
          f"({time.time() - t0:.0f}s)", flush=True)
    best, g = StripSmooth(s, d, iL, iR, dens, nS, nG).solve()
    print(f"RESULT strip {' '.join(a for a in sys.argv[1:] if a != '--gpu')}: upper bound {best:.6f}", flush=True)
