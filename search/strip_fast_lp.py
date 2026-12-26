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
    _fields_ = [('nv', ctypes.c_int64), ('ne', ctypes.c_int64)] + [(n, ctypes.c_void_p) for n in ('key', 'c', 'dst', 'vt', 'top', 'tb', 'm', 'ma', 's')]


class Step(ctypes.Structure):
    _fields_ = [(n, ctypes.c_double) for n in ('sigma', 'p', 'q', 'w', 'eps')]


def library():
    """bin/libimplicit_rows.so, rebuilt when the source is newer (needs nvcc; `module load cuda` outside the container)."""
    so, src = os.path.join(ROOT, 'bin', 'libimplicit_rows.so'), os.path.join(ROOT, 'csrc', 'implicit_rows.cu')
    if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(src):
        cmd = ('nvcc -O3 -std=c++17 --shared -Xcompiler -fPIC -gencode arch=compute_70,code=sm_70 -gencode arch=compute_90,code=sm_90 '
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


class FastOp:
    def __init__(self, ed, tab, W, dev='cuda:0'):
        import torch
        import strip_implicit_lp as L
        import strip_sym as SY
        from gol_density import strips as S
        self.torch, self.dev, self.dev0, self.lib, self.dtype = torch, dev, dev, library(), torch.float64
        key, deg, c, dst = ed['key'], ed['deg'], ed['c'], ed['dst']
        K, nl = tab.shape
        assert nl == 16
        self.K, self.nl, self.nh, self.N, self.nw = K, nl, len(key), len(c), len(W)
        TOP, BOT = S._topbot()
        T = lambda x, dt: torch.as_tensor(np.asarray(x), device=dev).to(dt)   # noqa: E731
        first = np.concatenate([[0], np.cumsum(deg, dtype=np.int64)[:-1]])
        assert int(deg.min()) > 0
        self.key = torch.as_tensor(key.view(np.int64), device=dev)
        self.cc = torch.as_tensor(c, device=dev).clone()
        self.cc[torch.as_tensor(first, device=dev)] |= 128
        # vertices that start before a tile, minus one: the vertex of the last row before it
        self.vt = T(np.searchsorted(first, np.arange(0, self.N, TILE, dtype=np.int64)) - 1, torch.int32)
        del first
        self.dst = torch.as_tensor(dst, device=dev)
        self.top, self.tb = T(TOP, torch.uint8), T([SY.flip_pair(int(g)) for g in BOT], torch.uint8)
        self.m = torch.zeros(self.N, dtype=torch.float32, device=dev)
        self.ma = torch.zeros(self.N, dtype=torch.float32, device=dev)
        self.s = torch.ones(self.N, dtype=torch.float32, device=dev)
        p = lambda t: ctypes.c_void_p(t.data_ptr())   # noqa: E731
        self.rows = Rows(self.nh, self.N, *[p(t) for t in (self.key, self.cc, self.dst, self.vt, self.top, self.tb, self.m, self.ma, self.s)])
        lut, nu, (pr, pc, pv), self.cls = L.window_space(W)
        self.nu = nu
        self.gi = T(np.flatnonzero(lut >= 0), torch.int64)                        # the windows among the 2^18 letter triples
        self.gw = T(lut[lut >= 0], torch.int64)
        chi = np.array([((x >> 1) & 1) + ((x >> 4) & 1) - 1 for x in range(64)], dtype=np.float64)
        self.chi = T(chi[(np.flatnonzero(lut >= 0) >> 6) & 63], torch.float64)
        self.pr, self.pc, self.pv = T(pr, torch.int64), T(pc, torch.int64), T(pv, torch.float64)
        self.gP = torch.zeros(K * nl, dtype=torch.float64, device=dev)
        self.gG = torch.zeros(1 << 18, dtype=torch.float64, device=dev)
        # which (state, letter) pairs the rows read: a sweep with multiplier 1
        *_, prep, psgn, pzero = L.phi_space(tab)
        self.m.fill_(1)
        gh = torch.zeros(self.nh, dtype=torch.float64, device=dev)
        self.sweep(ATMU, None, None, None, gh)
        used = (self.gP > 0).cpu().numpy()
        assert float(self.gG.sum()) == self.N
        self.m.zero_()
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
        self.dc = torch.ones(self.nv, dtype=torch.float32, device=dev)
        self.g = torch.zeros(self.nv, dtype=torch.float64, device=dev)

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
        P = torch.empty_like(self.gP)
        if not self.np_:
            P.zero_()
        elif absval:
            torch.index_select(x[self.o_p:self.o_u], 0, self.pi, out=P).mul_(self.ps.abs())
        else:
            assert self.lib.phi_expand(len(P), self.ptr(self.code), self.ptr(x[self.o_p:self.o_u]), self.ptr(P)) == 0
        v = (self.pv.abs() if absval else self.pv) * x[self.o_u:][self.pc]
        f = torch.zeros(self.nw, dtype=torch.float64, device=self.dev)
        if inf:
            f.scatter_reduce_(0, self.pr, v, reduce='amax')
            f = torch.maximum(f, x[0])
        else:
            f.index_add_(0, self.pr, v)
            f = f + x[0] if absval else f - x[0]
        G = torch.zeros(1 << 18, dtype=torch.float64, device=self.dev)
        G[self.gi] = f[self.gw] + const * self.chi
        return x[self.o_h:self.o_p], P, G

    def window_sums(self):
        return self.torch.zeros(self.nw, dtype=self.torch.float64, device=self.dev).index_add_(0, self.gw, self.gG[self.gi])

    def contract(self, g):
        """The columns eta, phi and u of A^T m from the sums of the last sweep (h is in g already)."""
        f = self.window_sums()
        g[0] = -f.sum()
        if self.np_:
            assert self.lib.phi_contract(self.np_, self.ptr(self.mem), self.ptr(self.gP), self.ptr(g[self.o_p:self.o_u])) == 0
        g[self.o_u:] = 0
        g[self.o_u:].index_add_(0, self.pc, self.pv * f[self.pr])

    def accumulate(self, mode, x, st=None, const=1.0, **kw):
        """A sweep with accumulation into self.g."""
        h, P, G = self.expand(x, const) if x is not None else (None, None, None)
        self.g[self.o_h:self.o_p].zero_()
        self.sweep(mode, h, P, G, self.g[self.o_h:self.o_p], st, **kw)
        self.contract(self.g)

    def precondition(self, ruiz=10):
        torch = self.torch
        for i in range(ruiz + 1):
            inf = i < ruiz
            h, P, G = self.expand(self.dc.double(), 0.0, True, inf)
            g = torch.zeros(self.nv, dtype=torch.float64, device=self.dev)
            self.sweep(STATINF if inf else STATONE, h, P, G, g[self.o_h:self.o_p])
            f = torch.zeros(self.nw, dtype=torch.float64, device=self.dev)
            if inf:
                f.scatter_reduce_(0, self.gw, self.gG[self.gi], reduce='amax')
                g[self.o_p:self.o_u].scatter_reduce_(0, self.pi.long(), self.gP * self.ps.abs(), reduce='amax')
                g[self.o_u:].scatter_reduce_(0, self.pc, self.pv.abs() * f[self.pr], reduce='amax')
                g[0] = f.max()
            else:
                f.index_add_(0, self.gw, self.gG[self.gi])
                g[self.o_p:self.o_u].index_add_(0, self.pi, self.gP * self.ps.abs())
                g[self.o_u:].index_add_(0, self.pc, self.pv.abs() * f[self.pr])
                g[0] = f.sum()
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
        self.sweep(VIOL, *self.expand(self.torch.as_tensor(y, dtype=self.torch.float64, device=self.dev)), stats=st)
        return tuple(st[:2].tolist())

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

    def residuals(self, y):
        """A y - b per row (float32) at an unscaled point."""
        r = self.torch.empty(self.N, dtype=self.torch.float32, device=self.dev)
        self.sweep(RESID, *self.expand(self.torch.as_tensor(y, dtype=self.torch.float64, device=self.dev)), r)
        return r

    def window_mass(self, mu):
        self.m.copy_(self.torch.as_tensor(mu))
        self.accumulate(ATMU, None)
        return self.window_sums()


    def chi2(self):
        """Sum of m chi^2 over the rows."""
        self.accumulate(ATMU, None)
        return float((self.gG[self.gi] * self.chi * self.chi).sum())

    def window_terms(self, y):
        """f(w), the window term of an unscaled point, per window."""
        x = self.torch.as_tensor(y, dtype=self.torch.float64, device=self.dev)
        return self.torch.zeros(self.nw, dtype=self.torch.float64, device=self.dev).index_add_(0, self.pr, self.pv * x[self.o_u:][self.pc])


class Result:
    pass


def solve(op, tol=1e-6, max_iter=300000, y0=None, mu0=None, omega0=None, omega_min=0.0, it0=0, check_every=64, log=print, log_every=300.0,
          checkpoint=None, checkpoint_every=1800.0, reflection=1.0, step_margin=0.95, time_limit=None, eps=0.0):
    """pdhg.solve_operator_halpern, row by row the same iteration.  y0, mu0 unscaled; the result too.
    eps > 0: the centre LP at eta = 0, minimize the sum over the rows of max(residual, -eps) (pdhg's row_eps)"""
    torch, lib = op.torch, op.lib
    t0 = time.time()
    op.precondition()
    n, dev, cost = op.nv, op.dev, 0.0 if eps else 1.0
    p = lambda t: ctypes.c_void_p(t.data_ptr())   # noqa: E731
    eta = step_margin / op.norm()
    op.m.fill_(1)
    nb = math.sqrt(op.chi2())                                              # ||b||, unscaled and scaled (b = -chi of the middle column)
    op.m.copy_(op.s)
    nbs = math.sqrt(op.chi2())
    ncs = float(op.dc[0]) * cost
    omega = float(omega0) if omega0 else (ncs / nbs if nbs > 0 and ncs > 0 else 1.0)
    if mu0 is not None:
        op.m.copy_(torch.as_tensor(np.asarray(mu0, dtype=np.float32)))
    else:
        op.m.zero_()
    op.ma.copy_(op.m)
    y = torch.zeros(n, dtype=torch.float64, device=dev)
    if y0 is not None:
        y.copy_(torch.as_tensor(y0)).div_(op.dc)
        if not cost:
            y[0] = 0
    op.accumulate(ATMU, None)
    aty = op.g * op.dc
    ya, atya = y.float(), aty.float()
    bar = torch.empty(n, dtype=torch.float64, device=dev)
    barT = torch.empty(n, dtype=torch.float64, device=dev)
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
        lib_ok(lib.cols_bar(n, cost, tau, p(y), p(aty), p(op.dc), p(bar), 0))
        it += 1
        check = it % check_every == 0 or it >= max_iter
        if not check:
            op.accumulate(ITER, bar, st)
        else:
            lib_ok(lib.cols_bar(n, cost, tau, p(y), p(aty), p(op.dc), p(barT), 1))
            hT, PT, GT = op.expand(barT)
            stats = torch.zeros(8, dtype=torch.float64, device=dev)
            op.accumulate(CHECK, bar, st, hT=hT, PT=PT, GT=GT, stats=stats)
            del hT, PT, GT
            S0, S1, S2, S3, S4, S5 = stats.tolist()[:6]
            pres = math.sqrt(S0)
            dobj, pobj = (S3 - eps * S5, S4) if eps else (S3, float(barT[0]))
            g0 = float(op.g[0])
            op.g[0] = g0 + 1 if cost else 0                                # the dual residual c0 + A^T mt (cost 1 on eta), taken back below
            dres = float(torch.linalg.norm(op.g))
            op.g[0] = g0
            barT.div_(op.dc)                                               # yt, scaled
            dy2 = float(torch.sum((barT - y).square_()))
            dya2 = float(torch.sum((barT - ya).square_()))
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
                del h, P, G
                if stop or save:
                    info = dict(iterations=it, omega=omega, kkt=kk, primal=pobj, dual=dobj)
                    yo = barT.mul_(op.dc).cpu().numpy()
                    if stop:
                        r = Result()
                        r.y, r.mu, r.iterations, r.omega, r.kkt, r.primal_obj, r.dual_obj, r.restarts, r.converged, r.timed_out = \
                            yo, op.m.cpu().numpy(), it, omega, kk, pobj, dobj, restarts, conv, timed
                        return r
                    checkpoint(yo, op.m.cpu().numpy(), info)
                    t_ck = time.time()
                lib_ok(lib.cols_restart(n, cost, tau, p(y), p(aty), p(ya), p(atya), p(op.dc), p(op.g)))
                if restart:
                    dyn, dmn = math.sqrt(dya2), math.sqrt(S2)
                    if dyn > 1e-12 and dmn > 1e-12:
                        omega = max(math.exp(0.5 * math.log(dmn / dyn) + 0.5 * math.log(omega)), omega_min)
                k, it_restart, r0, r_prev = 0, it, None, float('inf')
                restarts += 1
                continue
            h, P, G = op.expand(bar)
            op.sweep(UPDATE, h, P, G, None, st)
            del h, P, G
        lib_ok(lib.cols_step(n, cost, tau, st.p, st.q, st.w, p(y), p(aty), p(ya), p(atya), p(op.dc), p(op.g)))
        k += 1
    raise RuntimeError('no iterations')
