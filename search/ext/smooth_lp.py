"""Entropy-smoothed dual of the local LP:  min_h  (1/beta) log sum_P exp(beta v_P(h)),
v_P = P(origin) + sum_k h_k(P|S_k + d_k) - h_k(P|S_k).  max_P v_P(h) is a valid upper bound
on the LP value (and the certificate value for this h); E_pi[f] at the optimum is a lower bound."""
import sys, time
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, '..')
from lp3dcut import gather, enum_window

def index_terms(pats, a, b, T, dirs_list=((1, 0, 0), (0, 1, 0), (0, 0, 1)), origin=None):
    N = len(pats); A = a * b
    pos = lambda i, j, s: s * A + j * a + i
    if origin is None:
        origin = (a // 2, b // 2, T // 2)
    val = ((pats >> pos(*origin)) & 1).astype(np.float64)
    terms = []
    for (di, dj, ds) in dirs_list:
        Wi = [(i, j, s) for s in range(T - ds) for j in range(b - dj) for i in range(a - di)]
        k0 = gather(pats, [pos(i, j, s) for (i, j, s) in Wi])
        k1 = gather(pats, [pos(i + di, j + dj, s + ds) for (i, j, s) in Wi])
        keys, inv = np.unique(np.concatenate([k0, k1]), return_inverse=True)
        terms.append((inv[:N].astype(np.int32), inv[N:].astype(np.int32), len(keys)))
    return val, terms

class Smooth:
    def __init__(self, val, terms):
        self.val = val; self.terms = terms
        self.offs = np.cumsum([0] + [t[2] for t in terms])
        self.nv = int(self.offs[-1])
    def v(self, x):
        v = self.val.copy()
        for k, (i0, i1, n) in enumerate(self.terms):
            h = x[self.offs[k]:self.offs[k + 1]]
            v += h[i1] - h[i0]
        return v
    def fg(self, x, beta):
        v = self.v(x)
        m = v.max()
        e = np.exp(beta * (v - m))
        Z = e.sum()
        F = m + np.log(Z) / beta
        pi = e / Z
        g = np.empty(self.nv)
        for k, (i0, i1, n) in enumerate(self.terms):
            g[self.offs[k]:self.offs[k + 1]] = np.bincount(i1, pi, n) - np.bincount(i0, pi, n)
        return F, g
    def solve(self, betas=(30, 100, 300, 1000, 3000, 10000), x0=None, maxiter=3000, verbose=True):
        x = np.zeros(self.nv) if x0 is None else x0
        t0 = time.time()
        best = (np.inf, None)
        for beta in betas:
            r = minimize(self.fg, x, args=(beta,), jac=True, method="L-BFGS-B",
                         options=dict(maxiter=maxiter, maxcor=30, gtol=1e-12, ftol=1e-15))
            x = r.x
            v = self.v(x)
            ub = v.max()
            m = v.max(); e = np.exp(beta * (v - m)); pi = e / e.sum()
            lb = float((pi * self.val).sum())
            # consistency residual of pi
            g = r.jac
            if ub < best[0]:
                best = (ub, x.copy())
            if verbose:
                print(f"  beta {beta}: F={r.fun:.6f} upper(max v)={ub:.6f} E_pi f={lb:.6f} |grad|_1={np.abs(g).sum():.2e} it={r.nit} ({time.time()-t0:.0f}s)", flush=True)
        return best

if __name__ == "__main__":
    a, b, T = map(int, sys.argv[1:4])
    t0 = time.time()
    pats = enum_window(a, b, T, partial=True)
    print(f"window {a}x{b}x{T}: {len(pats)} patterns ({time.time()-t0:.0f}s)", flush=True)
    val, terms = index_terms(pats, a, b, T)
    print("vars", sum(t[2] for t in terms), flush=True)
    S = Smooth(val, terms)
    ub, x = S.solve()
    print(f"RESULT {a}x{b}x{T}: best upper bound {ub:.6f}")
    np.save(f"smooth_{a}{b}{T}.npy", x)
