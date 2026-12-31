"""The LP of search/strip_implicit_lp.py with 17 bytes a row: one CUDA sweep per iteration (csrc/implicit_rows.cu; 2026-12-26).

Same rows, same scaling and same iteration as ImplicitOp with pdhg.solve_operator_halpern (reflected restarted Halpern PDHG), but a sweep reads each row
once: it forms the residual, takes the multiplier step, adds the new multiplier into A^T m and writes the Halpern combination, so no vector over the rows is ever
stored except the letter (1 byte), the target (4), the multiplier, its anchor and the squared row scaling (float).  Multipliers are single, columns double precision.
Used by strip_implicit_lp.py with FAST=1 (one GPU, 16 letters, no mirror terms, no EXT)."""
import ctypes
import math
import os
import subprocess
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ITER, CHECK, UPDATE, COMMIT, NORMAL, ATMU, VIOL, GROW, STATINF, STATONE, RESID = range(11)
TILE = 256


class Rows(ctypes.Structure):
    _fields_ = [('nv', ctypes.c_int64), ('ne', ctypes.c_int64)] + [(n, ctypes.c_void_p) for n in ('key', 'c', 'dst', 'vt', 'top', 'tb', 'm', 'ma', 's', 'hist')]


class Step(ctypes.Structure):
    _fields_ = [(n, ctypes.c_double) for n in ('sigma', 'p', 'q', 'w', 'eps')]


def library():
    """bin/libimplicit_rows.so, rebuilt when the source is newer (needs nvcc; `module load cuda` outside the container)."""
    so, src = os.path.join(ROOT, 'bin', 'libimplicit_rows.so'), os.path.join(ROOT, 'csrc', 'implicit_rows.cu')
    if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(src):
        cmd = ('nvcc -O3 -std=c++17 --shared -Xcompiler -fPIC -gencode arch=compute_70,code=sm_70 -gencode arch=compute_80,code=sm_80 -gencode arch=compute_90,code=sm_90 -gencode arch=compute_120,code=sm_120 '
               f'-o {so}.tmp {src} && mv {so}.tmp {so}')
        r = subprocess.run(cmd, shell=True, capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError(f'build bin/libimplicit_rows.so with hpc/tools/build_cuda.sh (nvcc is not in the compute container): {r.stderr[:300]}')
    L = ctypes.CDLL(so)
    vp, i64, dbl = ctypes.c_void_p, ctypes.c_int64, ctypes.c_double
    L.rows_sweep.argtypes = [ctypes.c_int, ctypes.POINTER(Rows), ctypes.POINTER(Step)] + [vp] * 10
    L.phi_expand.argtypes = L.phi_contract.argtypes = [i64, vp, vp, vp]
    L.cols_bar.argtypes = [i64, dbl, dbl, vp, vp, vp, vp, ctypes.c_int]
    L.cols_step.argtypes = [i64, dbl, dbl, dbl, dbl, dbl] + [vp] * 6
    L.cols_restart.argtypes = [i64, dbl, dbl] + [vp] * 6
    return L


def sub_edges(ed, first, e):
    """The rows e (increasing) of the edge arrays ed as edge arrays of their own, for a FastOp on them alone: the vertices they touch, those with rows first.
    first: the first row of every vertex, and the number of rows.  Returns (ed, the vertices)."""
    e = np.asarray(e, dtype=np.int64)
    v, d = np.searchsorted(first, e, side='right') - 1, np.asarray(ed['dst'])[e]
    src, deg = np.unique(v, return_counts=True)
    ids = np.concatenate([src, np.setdiff1d(d, src)])
    at = np.full(len(ed['key']), -1, dtype=np.int32)
    at[ids] = np.arange(len(ids), dtype=np.int32)
    return dict(key=np.asarray(ed['key'])[ids], deg=np.concatenate([deg, np.zeros(len(ids) - len(src), dtype=np.int64)]).astype(np.uint8), c=np.asarray(ed['c'])[e].copy(), dst=at[d]), ids


class FastOp:
    tsg = None                                            # signs of the tie's columns (search/marked_lp.py: FourTies), None: all +
    tpos = None                                           # with signs: the places of G that rows read and that have a column; tat and tsg are for these only
    ng = 1 << 18                                          # the columns of the tie on 3 x w blocks start here in G (search/marked_lp.py: elsewhere)
    compact = False                                       # single precision for all that is made anew in an iteration (csrc/marked_rows_compact.cu)

    @property
    def real(self):
        return self.torch.float32 if self.compact else self.torch.float64

    def __init__(self, ed, tab, W, dev='cuda:0', parked=False):
        """parked: without the three arrays a row of the iteration (5 bytes a row stay), for solve_rows()."""
        import torch
        import strip_implicit_lp as L
        import strip_sym as SY
        from gol_density import strips as S
        self.torch, self.dev, self.dev0, self.lib, self.dtype = torch, dev, dev, library(), torch.float64
        key, deg, c = ed['key'], ed['deg'], ed['c']
        K, nl = tab.shape
        assert nl == 16
        self.K, self.nl, self.nh, self.N, self.nw = K, nl, len(key), len(c), len(W)
        TOP, BOT = S._topbot()
        T = lambda x, dt: torch.as_tensor(np.asarray(x), device=dev).to(dt)   # noqa: E731
        ns = int(np.count_nonzero(deg))                      # vertices without rows (sub_edges) come last; only their h is read
        assert (np.asarray(deg[:ns]) > 0).all()
        first = np.concatenate([[0], np.cumsum(deg[:ns], dtype=np.int64)[:-1]])
        self.load_rows(ed, first)
        # vertices that start before a tile, minus one: the vertex of the last row before it
        self.vt = T(np.searchsorted(first, np.arange(0, self.N, TILE, dtype=np.int64)) - 1, torch.int32)
        del first
        self.top, self.tb = T(TOP, torch.uint8), T([SY.flip_pair(int(g)) for g in BOT], torch.uint8)
        self.row_arrays(parked)
        p = lambda t: ctypes.c_void_p(t.data_ptr()) if t is not None else None   # noqa: E731
        self.rows = Rows(ns, self.N, *[p(t) for t in (self.key, self.cc, self.dst, self.vt, self.top, self.tb, self.m, self.ma, self.s)])
        lut, nu, (pr, pc, pv), self.cls = L.window_space(W)
        self.nu = nu
        self.gi = T(np.flatnonzero(lut >= 0), torch.int64)                        # the windows among the 2^18 letter triples
        self.gw = T(lut[lut >= 0], torch.int64)
        chi = np.array([((x >> 1) & 1) + ((x >> 4) & 1) - 1 for x in range(64)], dtype=np.float64)
        self.chi = T(chi[(np.flatnonzero(lut >= 0) >> 6) & 63], torch.float64)
        self.pr, self.pc, self.pv = T(pr, torch.int64), T(pc, torch.int64), T(pv, torch.float64)
        self.gP = torch.zeros(K * nl, dtype=torch.float64, device=dev)
        self.tw = int(os.environ.get('TIME_WIDTH') or 0)
        self.bounds = bool(self.tw and int(os.environ.get('TIME_BOUNDS', '0')))      # states may know fewer than w - 1 letters (strip_time_words, "the tie with bounds")
        tail = 0
        if self.tw:
            import strip_time_words
            tail = 8 * (strip_time_words.slots(self.tw)[2] if self.bounds else 8 ** (self.tw - 1)) + 8
        self.gG = torch.zeros((1 << 18) + tail, dtype=torch.float64, device=dev)   # the tail: 3 x w blocks (and the bounds), then 8 zeros for vertices too close to the start
        # which (state, letter) pairs the rows read: a sweep with multiplier 1
        *_, prep, psgn, pzero = L.phi_space(tab)
        self.ones()
        gh = torch.zeros(self.nh, dtype=torch.float64, device=dev)
        self.sweep(ATMU, None, None, None, gh)
        used = (self.gP > 0).cpu().numpy()
        assert float(self.gG.sum()) == self.N
        self.drop_ones()
        del gh
        use = used & ~pzero
        reps = np.unique(prep[use])
        pi = np.zeros(K * nl, dtype=np.int64)
        pi[use] = np.searchsorted(reps, prep[use])
        self.np_ = len(reps)
        self.pi, self.ps = T(pi, torch.int32), T(np.where(use, psgn, 0), torch.int8)
        self.full = (reps, prep, psgn, pzero)
        # the same map for the kernels phi_expand and phi_contract: the pairs of a reduced column are at most 4 images (torch's index_add_ took most of an iteration)
        code = np.where(use, psgn.astype(np.int64) * (pi + 1), 0)
        o = np.flatnonzero(use)
        o = o[np.argsort(pi[o], kind='stable')]
        cnt = np.bincount(pi[o], minlength=self.np_)
        assert self.np_ == 0 or cnt.max() <= 4
        mem = np.zeros((self.np_, 4), dtype=np.int32)
        mem[pi[o], np.arange(len(o)) - np.repeat(np.cumsum(cnt) - cnt, cnt)] = psgn[o] * (o + 1)
        self.code, self.mem = T(code, torch.int32), T(mem.ravel(), torch.int32)
        self.o_h, self.o_p = 1, 1 + self.nh
        self.o_u = self.o_p + self.np_
        self.o_r = self.o_m = self.nv = self.o_u + nu
        self.nr = self.nm = 0
        self.nt, self.o_t = 0, self.nv                       # TIME_WIDTH=w: the coupling in time on 3 x w blocks (search/strip_time_words.py), after u
        if self.tw:
            if self.bounds:
                hist, at, self.tid, link = strip_time_words.columns_bounds(tab, np.asarray(key)[:ns], self.tw)
                self.link, self.cum = link, np.cumsum(deg[:ns], dtype=np.int64)
                self.xi, self.xj = (T(self.o_t + e, torch.int64) for e in link)
                self.xm, self.xa, self.xs = (torch.zeros(link.shape[1], dtype=torch.float64, device=dev) for _ in range(3))
            else:
                hist, at, self.tid = strip_time_words.columns(tab, np.asarray(key)[:ns], self.tw)
            self.nt, self.tat, self.ntheta = int(at.max()) + 1, T(at, torch.int64), len(self.tid)      # Theta first, then its bounds
            self.hist = torch.as_tensor(hist.view(np.int64), device=dev)
            self.rows.hist = self.hist.data_ptr()
            self.nv += self.nt
        self.dc = torch.ones(self.nv, dtype=torch.float32, device=dev)
        self.g = torch.zeros(self.nv, dtype=torch.float64, device=dev)
        self.finish(parked)

    # ---- what a row stores on the card (strip_big_lp.BigOp stores nothing there)
    def load_rows(self, ed, first):
        t = self.torch
        self.key = t.as_tensor(ed['key'].view(np.int64), device=self.dev)
        self.cc = t.as_tensor(ed['c'], device=self.dev).clone()
        self.cc[t.as_tensor(first, device=self.dev)] |= 128
        self.dst = t.as_tensor(ed['dst'], device=self.dev)

    def row_arrays(self, parked):
        t = self.torch
        self.m = t.zeros(self.N, dtype=t.float32, device=self.dev)
        self.ma = None if parked else t.zeros(self.N, dtype=t.float32, device=self.dev)
        self.s = None if parked else t.ones(self.N, dtype=t.float32, device=self.dev)

    def scale_to_m(self):
        self.m.copy_(self.s)

    def ones(self):
        self.m.fill_(1)

    def drop_ones(self):
        self.m.zero_()

    def finish(self, parked):
        if parked:
            self.park()

    @staticmethod
    def ptr(t):
        assert t.is_contiguous()
        return ctypes.c_void_p(t.data_ptr())

    # ---- the sweep and the small columns around it
    def sweep(self, mode, h, P, G, gh=None, st=None, hT=None, PT=None, GT=None, stats=None):
        if gh is not None and mode not in (GROW, RESID):
            self.gP.zero_(), self.gG.zero_()
        p = lambda t: ctypes.c_void_p(t.data_ptr() if t is not None else None)   # noqa: E731
        st = st or Step(0, 0, 0, 0, 0)
        z = p(None)
        r = self.lib.rows_sweep(mode, ctypes.byref(self.rows), ctypes.byref(st), p(h), p(P), p(G), p(hT), p(PT), p(GT), p(gh) if gh is not None else z, p(self.gP), p(self.gG), p(stats))
        assert r == 0

    def expand(self, x, const=1.0, absval=False, inf=False):
        """The parts the rows read of an unscaled column vector x: h (a view), P on all (state, letter), G on the letter triples."""
        torch = self.torch
        x = x.to(self.real)
        P = torch.empty(len(self.gP), dtype=self.real, device=self.dev)
        if not self.np_:
            P.zero_()
        elif absval:
            torch.index_select(x[self.o_p:self.o_u], 0, self.pi, out=P).mul_(self.ps.abs())
        else:
            assert self.lib.phi_expand(len(P), self.ptr(self.code), self.ptr(x[self.o_p:self.o_u]), self.ptr(P)) == 0
        f = torch.zeros(self.nw, dtype=torch.float64, device=self.dev)
        self.tie(f, self.pr, self.pc, x[self.o_u:], absval, inf)
        if inf:
            f = torch.maximum(f, x[0])
        else:
            f = f + x[0] if absval else f - x[0]
        G = torch.zeros(len(self.gG), dtype=torch.float64, device=self.dev)
        G[self.gi] = f[self.gw] + const * self.chi
        if self.nt:
            if self.tsg is None:
                G[self.ng:-8] = x[self.o_t:][self.tat].double()
            else:
                G[self.tpos] = x[self.o_t:][self.tat].double() * (self.tsg.abs() if absval else self.tsg)
        return x[self.o_h:self.o_p], P, G

    def tie(self, out, to, at, x, absval=False, inf=False, step=1 << 24):
        """out[to] += pv * x[at] over the entries between u and the windows (inf: the largest instead of the sum); by pieces, a marked programme can have 10^8 of them"""
        for a in range(0, len(to), step):
            q = slice(a, a + step)
            v = ((self.pv[q].abs() if absval else self.pv[q]) * x[at[q]].double()).to(out.dtype)
            if inf:
                out.scatter_reduce_(0, to[q].long(), v, reduce='amax')
            else:
                out.index_add_(0, to[q], v)
        return out

    def window_sums(self):
        return self.torch.zeros(self.nw, dtype=self.torch.float64, device=self.dev).index_add_(0, self.gw, self.gG[self.gi])

    def contract(self, g):
        """The columns eta, phi and u of A^T m from the sums of the last sweep (h is in g already)."""
        f = self.window_sums()
        g[0] = -f.sum()
        if self.np_:
            assert self.lib.phi_contract(self.np_, self.ptr(self.mem), self.ptr(self.gP), self.ptr(g[self.o_p:self.o_u])) == 0
        g[self.o_u:] = 0
        self.tie(g[self.o_u:], self.pc, self.pr, f)
        if self.nt:                                          # g is 0 there: o_t > o_u
            g[self.o_t:].index_add_(0, self.tat, (self.gG[self.ng:-8] if self.tsg is None else self.gG[self.tpos] * self.tsg).to(g.dtype))

    def links(self, mode, x, st=None, xT=None, stats=None, g=None):
        """The rows y[i] - y[j] <= 0 between Theta and its bounds: what the kernel does for the rows of the graph."""
        t = self.torch
        diff = lambda v: v.index_select(0, self.xi) - v.index_select(0, self.xj)   # noqa: E731
        if mode in (STATINF, STATONE):
            a, b = x.index_select(0, self.xi), x.index_select(0, self.xj)
            q = self.xs.sqrt()
            v = (t.maximum(a, b) if mode == STATINF else a + b) * q
            self.xs.copy_(t.where(v > 0, self.xs / v, self.xs))
            for i in (self.xi, self.xj):
                g.scatter_reduce_(0, i, q, reduce='amax') if mode == STATINF else g.index_add_(0, i, q)
            return
        if mode == VIOL:
            r = diff(x).clamp_(min=0)
            return float(r.square().sum()), float(r.max()) if len(r) else 0.0
        if mode == ATMU:
            mt = self.xm
        elif mode == NORMAL:
            mt = self.xs * diff(x)
        else:
            mt = (self.xm + st.sigma * self.xs * diff(x)).clamp_(min=0)
        if mode == CHECK:
            rT, u, w = diff(xT).clamp_(min=0), mt - self.xm, mt - self.xa
            stats[0] += rT.square().sum()
            stats[1] += (u * u / self.xs).sum()
            stats[2] += (w * w / self.xs).sum()
        if g is not None:
            g.index_add_(0, self.xi, mt), g.index_add_(0, self.xj, mt, alpha=-1)
        if mode in (ITER, UPDATE):
            self.xm.mul_(st.p).add_(mt, alpha=st.q).add_(self.xa, alpha=st.w)
        elif mode == COMMIT:
            self.xm.copy_(mt), self.xa.copy_(mt)

    def link_start(self, mu):
        """Multipliers of the links that go with multipliers of the rows."""
        import strip_time_words
        e = np.flatnonzero(np.asarray(mu) > 0)
        v = np.searchsorted(self.cum, e, side='right')
        c = (self.cc[self.torch.as_tensor(e, device=self.dev)] & 63).cpu().numpy().astype(np.int64)
        hist, m, n = self.hist.cpu().numpy().view(np.uint64)[v], np.asarray(mu)[e].astype(np.float64), len(self.gG) - (1 << 18)
        x, y = (hist >> np.uint64(32)).astype(np.int64) * 8 + (c & 7), (hist & np.uint64(0xFFFFFFFF)).astype(np.int64) * 8 + (c >> 3)
        return strip_time_words.link_multipliers(np.bincount(x, m, n)[:-8], np.bincount(y, m, n)[:-8], self.tat.cpu().numpy(), self.link, self.tw)

    def accumulate(self, mode, x, st=None, const=1.0, xT=None, **kw):
        """A sweep with accumulation into self.g."""
        h, P, G = self.expand(x, const) if x is not None else (None, None, None)
        self.g[self.o_h:self.o_p].zero_()
        self.sweep(mode, h, P, G, self.g[self.o_h:self.o_p], st, **kw)
        self.contract(self.g)
        if self.bounds:
            self.links(mode, x, st, xT, kw.get('stats'), self.g)

    def precondition(self, ruiz=10):
        torch = self.torch
        if self.bounds:
            self.xs.fill_(1)
        for i in range(ruiz + 1):
            inf = i < ruiz
            h, P, G = self.expand(self.dc.double(), 0.0, True, inf)
            g = torch.zeros(self.nv, dtype=self.real, device=self.dev)
            self.sweep(STATINF if inf else STATONE, h, P, G, g[self.o_h:self.o_p])
            f = torch.zeros(self.nw, dtype=torch.float64, device=self.dev)
            if inf:
                f.scatter_reduce_(0, self.gw.long(), self.gG[self.gi], reduce='amax')
                g[self.o_p:self.o_u].scatter_reduce_(0, self.pi.long(), (self.gP * self.ps.abs()).to(g.dtype), reduce='amax')
                self.tie(g[self.o_u:], self.pc, self.pr, f, True, True)
                if self.nt:
                    g[self.o_t:].scatter_reduce_(0, self.tat, (self.gG[self.ng:-8] if self.tsg is None else self.gG[self.tpos] * self.tsg.abs()).to(g.dtype), reduce='amax')
                g[0] = f.max()
            else:
                f.index_add_(0, self.gw, self.gG[self.gi])
                g[self.o_p:self.o_u].index_add_(0, self.pi, (self.gP * self.ps.abs()).to(g.dtype))
                self.tie(g[self.o_u:], self.pc, self.pr, f, True)
                if self.nt:
                    g[self.o_t:].index_add_(0, self.tat, (self.gG[self.ng:-8] if self.tsg is None else self.gG[self.tpos] * self.tsg.abs()).to(g.dtype))
                g[0] = f.sum()
            if self.bounds:
                self.links(STATINF if inf else STATONE, self.dc.double(), g=g)
            g.mul_(self.dc)
            self.dc /= torch.where(g > 0, g, torch.ones_like(g)).sqrt_().float()

    def norm(self, iters=40, seed=0):
        """||D_r A D_c||_2 by power iteration."""
        torch = self.torch
        v = torch.randn(self.nv, generator=torch.Generator(device='cpu').manual_seed(seed), dtype=torch.float64).to(self.dev)
        v /= torch.linalg.norm(v)
        x = 1.0
        for _ in range(iters):
            self.accumulate(NORMAL, v.mul_(self.dc), const=0.0)
            torch.mul(self.g, self.dc, out=v)
            x = float(torch.linalg.norm(v))
            v /= x
        return math.sqrt(x)

    def viol(self, y):
        """(sum of squares, maximum) of the positive parts of A y - b at an unscaled point."""
        st = self.torch.zeros(4, dtype=self.torch.float64, device=self.dev)
        x = self.torch.as_tensor(y, dtype=self.torch.float64, device=self.dev)
        self.sweep(VIOL, *self.expand(x), stats=st)
        a, b = st[:2].tolist()
        if self.bounds:
            c, d = self.links(VIOL, x)
            a, b = a + c, max(b, d)
        return a, b

    def grow(self, y, sweeps, eta):
        """strip_implicit_lp.grow: h raised to what its rows ask for, `sweeps` times (phi, f fixed)."""
        torch = self.torch
        y = torch.as_tensor(y, dtype=torch.float64, device=self.dev).clone()
        y[0] = max(float(y[0]), eta)
        for i in range(sweeps):
            up = torch.zeros(self.nh, dtype=torch.float32, device=self.dev)
            self.sweep(GROW, *self.expand(y), up)
            y[self.o_h:self.o_p] += up
            if float(up.max()) < 1e-7:
                break
        print(f'WARM_GROW: eta {float(y[0]):.6f}, {i + 1} sweeps, largest violation left {float(up.max()):.3f}, {int((up > 1e-6).sum())} of {self.nh} vertices still rising', flush=True)
        return y.cpu().numpy()

    def park(self):
        """Frees the three arrays a row of the iteration (12 of 17 bytes); residuals() works without them."""
        self.m = self.ma = self.s = None
        self.rows.m = self.rows.ma = self.rows.s = None
        self.torch.cuda.empty_cache()

    def unpark(self):
        if self.m is None:
            t = self.torch
            self.m, self.ma, self.s = t.zeros(self.N, dtype=t.float32, device=self.dev), t.zeros(self.N, dtype=t.float32, device=self.dev), t.ones(self.N, dtype=t.float32, device=self.dev)
            self.rows.m, self.rows.ma, self.rows.s = (x.data_ptr() for x in (self.m, self.ma, self.s))

    def residuals(self, y):
        """A y - b per row (float32) at an unscaled point."""
        r = self.torch.empty(self.N, dtype=self.torch.float32, device=self.dev)
        self.sweep(RESID, *self.expand(self.torch.as_tensor(y, dtype=self.torch.float64, device=self.dev)), r)
        return r

    def window_mass(self, mu):
        t, parked = self.torch, self.m is None
        if parked:                                           # the multipliers alone
            self.m = t.zeros(self.N, dtype=t.float32, device=self.dev)
            self.rows.m = self.m.data_ptr()
        self.m.copy_(t.as_tensor(mu))
        self.accumulate(ATMU, None)
        w = self.window_sums()
        if parked:
            self.park()
        return w


    def chi2(self):
        """Sum of m chi^2 over the rows."""
        self.accumulate(ATMU, None)
        return float((self.gG[self.gi] * self.chi * self.chi).sum())

    def window_terms(self, y):
        """f(w), the window term of an unscaled point, per window."""
        x = self.torch.as_tensor(y, dtype=self.torch.float64, device=self.dev)
        return self.tie(self.torch.zeros(self.nw, dtype=self.torch.float64, device=self.dev), self.pr, self.pc, x[self.o_u:])


def count(b):
    """The number of True in a mask, by pieces (torch's sum turns all of it into 8-byte integers first)."""
    return sum(int(b[a:a + (1 << 26)].sum()) for a in range(0, len(b), 1 << 26))


def dot(a, b, step=1 << 26):
    """in double precision, by pieces if the vectors are single"""
    if a.element_size() == 8:
        return float(a.dot(b))
    return sum(float(a[i:i + step].double().dot(b[i:i + step].double())) for i in range(0, len(a), step))


def apart(a, b, step=1 << 26, more=None):
    """the square of the distance (more: a - b - more), by pieces: one vector of doubles for all columns was the largest thing on the card for a moment"""
    return sum(float((a[i:i + step].double() - b[i:i + step] - (0 if more is None else more[i:i + step])).square_().sum()) for i in range(0, len(a), step))


class Result:
    pass


def solve(op, tol=1e-6, max_iter=300000, y0=None, mu0=None, mux0=None, omega0=None, omega_min=0.0, it0=0, check_every=64, log=print, log_every=300.0,
          checkpoint=None, checkpoint_every=1800.0, reflection=1.0, step_margin=0.95, time_limit=None, eps=0.0, fixed=False, omega_max=math.inf):
    """pdhg.solve_operator_halpern, row by row the same iteration.  y0, mu0 unscaled; the result too.
    omega_max: a ceiling for the weight between primal and dual steps.  Where bounds hold the unknowns (op.box) they hardly move between restarts, and the weight rises for that reason alone
    (unit 302's table, 2026-12-30: 1.7e-6 to 7e-4 in four stretches, then few multipliers, KKT 4e-3 and a value above the true one)
    fixed: eta stays 0 (the caller has shifted chi): only a point that satisfies every row is asked for, no cost.
    eps > 0: the centre LP at eta = 0, minimize the sum over the rows of max(residual, -eps) (pdhg's row_eps)"""
    torch, lib = op.torch, op.lib
    slim = op.compact                                                      # csrc/marked_rows_compact.cu: y is the difference to its anchor ya, the anchor of the multipliers a list, and barT has the room of atya while it is needed
    assert not (slim and eps)
    t0 = time.time()
    op.precondition()
    n, dev, cost = op.nv, op.dev, 0.0 if eps or fixed else 1.0
    p = lambda t: ctypes.c_void_p(t.data_ptr())   # noqa: E731
    eta = step_margin / op.norm()
    op.m.fill_(1)
    nb = math.sqrt(op.chi2())                                              # ||b||, unscaled and scaled (b = -chi of the middle column)
    op.scale_to_m()
    nbs = math.sqrt(op.chi2())
    ncs = float(op.dc[0]) * cost
    omega = min(float(omega0) if omega0 else (ncs / nbs if nbs > 0 and ncs > 0 else 1.0), omega_max)
    if mu0 is not None:
        op.m.copy_(torch.as_tensor(np.asarray(mu0, dtype=np.float32)))
    else:
        op.m.zero_()
    op.anchor() if slim else op.ma.copy_(op.m)
    if op.bounds:
        op.xm.copy_(torch.as_tensor(mux0 if mux0 is not None and len(mux0) == len(op.xm) else op.link_start(mu0) if mu0 is not None else np.zeros(len(op.xm))))
        op.xa.copy_(op.xm)
    if slim:
        y, ya = op.split(y0 if y0 is not None else np.zeros(n))
        if not cost:
            y[0] = ya[0] = 0
    else:
        y = torch.zeros(n, dtype=torch.float64, device=dev)
    if y0 is not None and not slim:
        y.copy_(torch.as_tensor(y0)).div_(op.dc)
        if not cost:
            y[0] = 0
    op.accumulate(ATMU, None)
    aty = op.g * op.dc
    if slim:
        atya, away = aty.clone(), torch.empty(n, dtype=op.real, pin_memory=True)
    else:
        ya, atya = y.float(), aty.float()
        barT = torch.empty(n, dtype=op.real, device=dev)
    bar = torch.empty(n, dtype=op.real, device=dev)
    also = (p(ya),) if slim else ()
    at_bound = 1e-12 if op.real == torch.float64 else 1e-6            # how near to its bound a number counts as being there
    k, restarts, it, it_restart = 0, 0, int(it0), int(it0)
    r0, r_prev, conv, timed = None, float('inf'), False, False
    t_log = t_ck = time.time()
    stopf = os.environ.get('STOP_SOLVE')
    it_log, kk = it, None
    rho = reflection
    lib_ok = lambda r: None if r == 0 else (_ for _ in ()).throw(RuntimeError('cuda'))   # noqa: E731
    while it < max_iter:
        tau, sigma = eta / omega, eta * omega
        a1, a0 = (k + 1) / (k + 2), 1.0 / (k + 2)
        st = Step(sigma, -a1 * rho, a1 * (1 + rho), a0, eps)
        lib_ok(lib.cols_bar(n, cost, tau, p(y), p(aty), p(op.dc), p(bar), 0, *also))
        it += 1
        check = it % check_every == 0 or it >= max_iter
        if not check:
            op.accumulate(ITER, bar, st)
        else:
            if slim:
                away.copy_(atya)
                barT = atya
            lib_ok(lib.cols_bar(n, cost, tau, p(y), p(aty), p(op.dc), p(barT), 1, *also))
            hT, PT, GT = op.expand(barT)
            stats = torch.zeros(8, dtype=torch.float64, device=dev)
            if slim:                                                       # two sweeps, so one P and one G at a time
                op.sweep(VIOL, hT, PT, GT, stats=stats)
                S0, hT, PT, GT = float(stats[0]), None, None, None
                op.accumulate(CHECK, bar, st, stats=stats.zero_())
                stats[0] = S0
            else:
                op.accumulate(CHECK, bar, st, xT=barT, hT=hT, PT=PT, GT=GT, stats=stats)
            del hT, PT, GT
            S0, S1, S2, S3, S4, S5 = stats.tolist()[:6]
            pres = math.sqrt(S0)
            dobj, pobj = (S3 - eps * S5, S4) if eps else (S3, float(barT[0]))
            g0 = float(op.g[0])
            op.g[0] = g0 + 1 if cost else 0                                # the dual residual c0 + A^T mt (cost 1 on eta), taken back below
            box = getattr(op, 'box', None)                                 # (first column, lo, hi): columns held between bounds; what pushes against a bound counts in the dual value
            if box:
                q, yb = op.g[box[0]:], barT[box[0]:]
                red = torch.where(((q > 0) & (yb <= box[1] + at_bound)) | ((q < 0) & (yb >= box[2] - at_bound)), q, 0.0)
                dobj += dot(red, yb)
                dres = math.sqrt(max(0.0, dot(op.g[:box[0]], op.g[:box[0]]) + dot(q - red, q - red)))
                del q, yb, red
            else:
                dres = float(torch.linalg.norm(op.g))
            op.g[0] = g0
            barT.div_(op.dc)                                               # yt, scaled
            dy2, dya2 = apart(barT, ya, more=y) if slim else apart(barT, y), apart(barT, ya)
            rfp = math.sqrt(omega * dy2 + S1 / omega)
            kk = max(pres / (1 + nb), dres / (1 + cost), abs(pobj - dobj) / (1 + abs(pobj) + abs(dobj)))
            now = time.time()
            if log and (now - t_log >= log_every or kk <= tol):
                log(f'  halpern it {it:7d}  kkt {kk:.2e}  primal {pobj:.9f}  dual {dobj:.9f}  pres {pres:.1e} dres {dres:.1e}  eta {eta:.2e} omega {omega:.2e}  '
                    f'restarts {restarts}  {(now - t_log) / max(1, it - it_log):.4f}s/it  {now - t0:.0f}s')
                t_log, it_log = now, it
            conv = kk <= tol
            timed = (bool(time_limit) and now - t0 > time_limit) or bool(stopf and os.path.exists(stopf))      # STOP_SOLVE=file: end here and save the point
            restart = False
            if not (conv or timed):
                r0 = rfp if r0 is None else r0
                restart = rfp <= 0.2 * r0 or (rfp <= 0.8 * r0 and rfp > r_prev) or (it - it_restart) >= 0.36 * it
                r_prev = rfp
            save = checkpoint is not None and not conv and now - t_ck >= checkpoint_every
            stop = conv or timed or it >= max_iter
            if restart or stop or save:                                   # go to T(z): a restart, the end, or a checkpoint (which costs one, as resuming does)
                h, P, G = op.expand(bar)
                op.sweep(COMMIT, h, P, G, None, st)
                if op.bounds:
                    op.links(COMMIT, bar, st)
                del h, P, G
                if stop or save:
                    info = dict(iterations=it, omega=omega, kkt=kk, primal=pobj, dual=dobj, **(dict(mux=op.xm.cpu().numpy()) if op.bounds else {}))
                    yo = barT.mul_(op.dc).cpu().numpy()
                    if stop:
                        r = Result()
                        r.y, r.mu, r.iterations, r.omega, r.kkt, r.primal_obj, r.dual_obj, r.restarts, r.converged, r.timed_out = \
                            yo, op.m.cpu().numpy(), it, omega, kk, pobj, dobj, restarts, conv, timed
                        r.mux = info.get('mux')
                        return r
                    checkpoint(yo, op.m.cpu().numpy(), info)
                    t_ck = time.time()
                if slim and op.anchor():
                    op.accumulate(ATMU, None)
                lib_ok(lib.cols_restart(n, cost, tau, p(y), p(aty), p(ya), p(atya), p(op.dc), p(op.g)))
                if restart:
                    dyn, dmn = math.sqrt(dya2), math.sqrt(S2)
                    if dyn > 1e-12 and dmn > 1e-12:
                        omega = min(max(math.exp(0.5 * math.log(dmn / dyn) + 0.5 * math.log(omega)), omega_min), omega_max)
                k, it_restart, r0, r_prev = 0, it, None, float('inf')
                restarts += 1
                continue
            if slim:
                atya.copy_(away)
            h, P, G = op.expand(bar)
            op.sweep(UPDATE, h, P, G, None, st)
            if op.bounds:
                op.links(UPDATE, bar, st)
            del h, P, G
        lib_ok(lib.cols_step(n, cost, tau, st.p, st.q, st.w, p(y), p(aty), p(ya), p(atya), p(op.dc), p(op.g)))
        k += 1
    raise RuntimeError('no iterations')


def slack_bound(above, th, room, top):
    """The slack below which rows are taken: th, or less until at most `room` rows are taken; above(t) = number of rows violated by more than t.
    Violated rows count whatever th > 0 is, so if they alone are too many the answer is negative: only rows violated by more than -answer (top: the largest violation).
    (2026-12-27: a loop that only lowered th never ended in that case.)"""
    for _ in range(20):
        if above(-th) <= room:
            return th
        th *= 0.7
    if above(0.0) <= room:
        return 0.0
    lo, hi = 0.0, max(top, 0.0)                               # above(lo) > room >= above(hi) = 0
    for _ in range(30):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if above(mid) <= room else (mid, hi)
    return -hi


def solve_rows(op, ed, tab, W, theta, tol=1e-6, max_iter=300000, y0=None, mu0=None, mux0=None, omega0=None, omega_min=0.0, it0=0, log=print, log_every=300.0, checkpoint=None, checkpoint_every=1800.0, step=2500):
    """solve() on the nearly tight rows, for tables whose rows do not all fit with their multipliers (ROWGEN=theta, 2026-12-26).

    op: all rows, parked (5 bytes a row).  The LP is solved on the rows with slack < theta at the point, or a positive multiplier; after `step` iterations (twice as many each time) every
    row is looked at, and if one outside is violated, all with slack < theta / 2 join and it goes on from there.  Ends when the smaller LP has converged and no row outside is
    violated by more than the worst inside (out of iterations: at most 4 stretches of a twentieth more for that): then the point is one of the whole LP, with multiplier 0 on the rows left out.  The KKT error returned counts all rows."""
    torch, t0 = op.torch, time.time()
    first = np.concatenate([[0], np.cumsum(ed['deg'], dtype=np.int64)])
    y, it, om = np.array(y0, dtype=np.float64), int(it0), omega0
    mu = np.zeros(op.N, dtype=np.float32) if mu0 is None else np.maximum(np.asarray(mu0), 0).astype(np.float32)
    cap = max(1 << 20, int((torch.cuda.get_device_properties(op.dev).total_memory * 0.94 - torch.cuda.memory_allocated(op.dev) - 60 * op.nv - 1e9) / 17))      # what the card holds
    if 'ROWGEN_CAP' in os.environ:                           # fewer, for tests
        cap = min(cap, int(float(os.environ['ROWGEN_CAP'])))

    def near(th, keep):
        """The rows of keep(a, b), and those with slack < th (less if there is no room for them, see slack_bound)."""
        base = torch.zeros(op.N, dtype=torch.bool, device=op.dev)
        keep(base)
        if count(base) > 0.6 * cap and keep is not with_mu:         # the old rows that carry nothing go again
            base.zero_()
            with_mu(base)
        n = count(base)
        if n > cap:
            raise MemoryError(f'{n} rows carry a multiplier, room for {cap}')
        r = op.residuals(y)
        th = slack_bound(lambda t: count(r > t), th, int(min(0.8 * cap, cap - n)), float(r.max()))
        if th < 0:
            log(f'  rows: more violated rows than the card holds; those violated by more than {-th:.2g} join')
        pick = r > -th
        del r
        pick |= base
        return pick, th

    def with_mu(pick):
        for a in range(0, op.N, 1 << 28):
            pick[a:a + (1 << 28)] |= torch.as_tensor(mu[a:a + (1 << 28)], device=op.dev) > 0

    def with_old(pick):
        for a in range(0, len(S), 1 << 27):
            pick[torch.as_tensor(S[a:a + (1 << 27)], device=op.dev)] = True
    pick, th = near(theta, with_mu)
    theta = max(th, 1e-3)
    S, o2, t_ck, res, extra = None, None, time.time(), None, 0
    nbs = None
    while True:
        if o2 is None:
            S = torch.nonzero(pick).ravel().cpu().numpy()
            torch.cuda.empty_cache()
            sub, ids = sub_edges(ed, first, S)
            o2 = FastOp(sub, tab, W, op.dev)
            to = np.searchsorted(op.full[0], o2.full[0])
            assert (op.full[0][to] == o2.full[0]).all() and o2.nu == op.nu
            del sub
            log(f'  rows: slack < {theta:.2g}: {len(S)} of {op.N} in the LP ({len(S) / op.N:.3f}), {len(ids)} vertices, {len(to)} phi columns; {torch.cuda.memory_allocated(op.dev) / 1e9:.1f} GB  {time.time() - t0:.0f}s')
        o2.s.fill_(1), o2.dc.fill_(1)
        ys = np.concatenate([y[:1], y[op.o_h:op.o_p][ids], y[op.o_p:op.o_u][to], y[op.o_u:]])
        res = solve(o2, tol=tol, max_iter=min(it + step, max_iter), y0=ys, mu0=mu[S], omega0=om, omega_min=omega_min, it0=it, log=log, log_every=log_every)
        it, om, step = res.iterations, res.omega, 2 * step
        y[0], y[op.o_u:] = res.y[0], res.y[o2.o_u:]
        y[op.o_h + ids], y[op.o_p + to] = res.y[o2.o_h:o2.o_p], res.y[o2.o_p:o2.o_u]
        mu[S] = res.mu
        inside = o2.viol(res.y)
        o2.m.fill_(1)
        nbs = float(o2.torch.sqrt(torch.tensor(o2.chi2())))
        whole = op.viol(y)
        kkt = max(res.kkt, whole[0] ** 0.5 / (1 + nbs))
        log(f'  rows: after {it} iterations {"" if res.converged else "not "}converged; worst violation {inside[1]:.2e} inside, {whole[1]:.2e} on all rows; norm {inside[0] ** 0.5:.2e}, {whole[0] ** 0.5:.2e}  {time.time() - t0:.0f}s')
        more = whole[1] > max(1.0001 * inside[1], 1e-7)
        if more and it >= max_iter and extra < 4 and not res.timed_out:       # out of iterations with rows outside still violated: a few short stretches with them
            extra, max_iter = extra + 1, it + max(1000, max_iter // 20)
        end = res.timed_out or it >= max_iter
        if (res.converged and not more) or end:
            break
        if checkpoint is not None and time.time() - t_ck >= checkpoint_every:
            checkpoint(y, mu, dict(iterations=it, omega=om, kkt=kkt, primal=float(y[0]), dual=res.dual_obj))
            t_ck = time.time()
        if more:
            o2 = None
            torch.cuda.empty_cache()
            pick, _ = near(theta / 2, with_old)
    out = Result()
    out.y, out.mu, out.iterations, out.omega, out.kkt, out.primal_obj, out.dual_obj, out.restarts, out.converged, out.timed_out = y, mu, it, om, kkt, float(y[0]), res.dual_obj, res.restarts, res.converged, res.timed_out
    return out
