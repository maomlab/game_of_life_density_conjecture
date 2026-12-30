"""Strips of five rows of ONE configuration x, for the tie on one 3 x 3 block (2026-12-30, ROADMAP H.8).

e(x) = x + F(x) - 1 + T(x) - T(F(x)) at a cell, T a function of the 3 x 3 block: it depends on the 5 x 5 block of x and on nothing else.  If the mean of e is at most eta on every x, every oscillator (and
the long-time average of every configuration) has density at most 1/2 + eta / 2, for T cancels over time.  Here the mean is bounded by five rows and w columns:
    e(E) + phi(rows 0-3 of E) - phi(rows 1-4 of E) + h(columns 1..w-1) - h(columns 0..w-2) <= eta        for every 5 x w block E,
phi and h cancel along the plane.  Unknown: eta, the 102 numbers of T, phi on 4 x w blocks, h on 5 x (w - 1) blocks; 2^(5 w) rows, made on the card, never stored but for two index arrays.

usage: strip_x5.py W OUT.npz [START.npz]        env FIX_T=theta file (2^18 doubles, search/tie_cyl.py): T is held there; ITERS, TOL, LOG_EVERY"""
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(os.path.dirname(HERE), 'src')]
from gol_density import pdhg          # noqa: E402


def classes():
    """the 102 classes of 3 x 3 blocks under the eight symmetries, cell (row r, column c) at bit 3 r + c"""
    w = np.arange(512)
    b = (w[:, None] >> np.arange(9) & 1).reshape(-1, 3, 3)
    im = [np.rot90(a, k, (1, 2)) for a in (b, b[:, :, ::-1]) for k in range(4)]
    low = np.min([(a.reshape(-1, 9) << np.arange(9)).sum(1) for a in im], axis=0)
    return np.unique(low, return_inverse=True)[1].reshape(-1)


def cells(E, w):
    """bit of row r, column c of the blocks E: column c is the letter at bits 5 c to 5 c + 4"""
    return lambda r, c: E >> (5 * c + r) & 1


class X5(pdhg.SparseOperator):
    def __init__(self, w, dev, dtype=None, T=None):
        import torch as t
        assert w >= 5
        self.torch, self.w, self.dev0, self.devices, self.dtype = t, w, dev, [dev], dtype or t.float32
        self.N, self.S, self.K = 1 << 5 * w, 1 << 5 * (w - 1), 1 << 4 * w
        cl = t.as_tensor(classes(), device=dev)
        self.nt = int(cl.max()) + 1
        self.nv = 1 + self.nt + self.S + self.K                                    # eta, T, h, phi
        self.shards = [{'dev': dev, 'a': 0, 'b': self.N}]
        self.top4, self.bot4 = (t.empty(self.N, dtype=t.int32, device=dev) for _ in range(2))
        self.tx, self.ty = (t.empty(self.N, dtype=t.uint8, device=dev) for _ in range(2))
        e = t.empty(self.N, dtype=t.int8, device=dev)
        for a in range(0, self.N, 1 << 24):
            E = t.arange(a, min(a + (1 << 24), self.N), device=dev)
            x = cells(E, w)
            s = slice(a, a + len(E))
            self.top4[s] = sum((E >> 5 * c & 15) << 4 * c for c in range(w)).int()
            self.bot4[s] = sum((E >> 5 * c + 1 & 15) << 4 * c for c in range(w)).int()
            y = {}
            for r in range(1, 4):
                for c in range(1, 4):
                    n = sum(x(r + i, c + j) for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j)
                    y[r, c] = (n == 3) | ((n == 2) & (x(r, c) == 1))
            bx = sum(x(r, c) << 3 * (r - 1) + c - 1 for r in range(1, 4) for c in range(1, 4))
            by = sum(y[r, c].long() << 3 * (r - 1) + c - 1 for r in range(1, 4) for c in range(1, 4))
            self.tx[s], self.ty[s] = cl[bx].to(t.uint8), cl[by].to(t.uint8)
            e[s] = (x(2, 2) + y[2, 2].long() - 1).to(t.int8)
        self.fixed = None if T is None else t.as_tensor(T, dtype=self.dtype, device=dev)
        b = -e.to(self.dtype)
        if T is not None:
            b -= self.fixed[self.tx.long()] - self.fixed[self.ty.long()]
        self.b = [b]
        self.c0 = t.zeros(self.nv, dtype=self.dtype, device=dev)
        self.c0[0] = 1
        self.dr = [t.ones(1, dtype=self.dtype, device=dev)]
        self.dc = t.ones(self.nv, dtype=self.dtype, device=dev)

    def split(self, y):
        a = 1 + self.nt
        return y[0], y[1:a], y[a:a + self.S], y[a + self.S:]

    def A(self, y):
        t = self.torch
        eta, T, h, phi = self.split(y)
        r = h.repeat_interleave(32) - h.repeat(32)                                # E = target << 5 | first letter = last letter << 5 (w - 1) | source
        r -= eta
        for a in range(0, self.N, 1 << 26):
            s = slice(a, a + (1 << 26))
            r[s] += phi[self.top4[s]] - phi[self.bot4[s]]
            if self.fixed is None:
                r[s] += T[self.tx[s].int()] - T[self.ty[s].int()]
        return [r]

    def AT(self, mu):
        t, m = self.torch, mu[0]
        out = t.zeros(self.nv, dtype=self.dtype, device=self.dev0)
        eta, T, h, phi = self.split(out)
        eta -= m.sum(dtype=t.float64).to(self.dtype)
        h += m.view(-1, 32).sum(1) - m.view(32, -1).sum(0)
        for a in range(0, self.N, 1 << 26):
            s = slice(a, a + (1 << 26))
            phi.index_add_(0, self.top4[s], m[s])
            phi.index_add_(0, self.bot4[s], m[s], alpha=-1)
            if self.fixed is None:
                T.index_add_(0, self.tx[s].int(), m[s])
                T.index_add_(0, self.ty[s].int(), m[s], alpha=-1)
        return out

    def precondition(self, iters=10):
        """columns by one over the root of the number of their entries, up to a common factor"""
        t = self.torch
        n = t.ones(self.nv, dtype=self.dtype, device=self.dev0)
        n[0] = self.N
        n[1 + self.nt:1 + self.nt + self.S] = 64
        n[1 + self.nt + self.S:] = 2 * self.N / self.K
        if self.fixed is None:
            n[1:1 + self.nt] = (t.bincount(self.tx.int(), minlength=self.nt) + t.bincount(self.ty.int(), minlength=self.nt)).to(self.dtype).clamp(min=1)
        self.dc = (64 / n).sqrt()
        self.dr = [t.full((1,), 1 / 8.0, dtype=self.dtype, device=self.dev0)]

    def certify(self, y, sweeps=2000):
        """a bound that holds: phi and T of y, h settled in float64, the largest gain that remains; returns (value, whether h came to rest)"""
        t = self.torch
        eta, T, h, phi = (v.double() for v in self.split(y))
        w = -self.b[0].double()
        for a in range(0, self.N, 1 << 25):
            s = slice(a, a + (1 << 25))
            w[s] += phi[self.top4[s]] - phi[self.bot4[s]] + (T[self.tx[s].int()] - T[self.ty[s].int()] if self.fixed is None else 0)
        best = np.inf
        for i in range(sweeps):                                                    # any h gives a bound: the largest w + h(target) - h(source)
            g = (w.view(-1, 32) + h.view(-1, 1)).reshape(-1)                       # by target and first letter
            best = min(best, float((g - h.repeat(32)).max()))
            new = g.reshape(32, -1).amax(0) - best
            d = float((new - h).abs().max())
            h = t.maximum(h, new) if i % 2 else (h + new) / 2
            if d < 1e-7:
                break
        return best


def main():
    import torch as t
    E = os.environ
    w, out = int(sys.argv[1]), sys.argv[2]
    T = None
    if E.get('FIX_T') or E.get('START_T'):
        th = np.fromfile(E.get('FIX_T') or E['START_T'])[:512]
        T = np.zeros(classes().max() + 1)
        T[classes()] = th
    t0 = time.time()
    op = X5(w, 'cuda:0' if t.cuda.is_available() else 'cpu', T=T if E.get('FIX_T') else None)
    print(f'{op.N} rows, {op.nv} unknowns, {time.time() - t0:.0f}s', flush=True)
    y0 = np.load(sys.argv[3])['y'] if len(sys.argv) > 3 else None
    if y0 is None and T is not None and op.fixed is None:
        y0 = np.zeros(op.nv)
        y0[1:1 + op.nt] = T
    r = pdhg.solve_operator_halpern(op, tol=float(E.get('TOL', '1e-6')), max_iter=int(E.get('ITERS', '20000')), y0=y0, log=lambda m: print(m, flush=True), log_every=float(E.get('LOG_EVERY', '30')), omega0=float(E.get('OMEGA0', '0')) or None)
    v = op.certify(t.as_tensor(r.y, dtype=op.dtype, device=op.dev0))
    print(f'w = {w}: primal {r.primal_obj:.7f} dual {r.dual_obj:.7f} KKT {r.kkt:.1e} after {r.iterations}; holds on every row with {v:.7f}: density <= {0.5 + v / 2:.7f} ({time.time() - t0:.0f}s)', flush=True)
    np.savez(out, y=r.y, value=v, w=w)


if __name__ == '__main__':
    main()
