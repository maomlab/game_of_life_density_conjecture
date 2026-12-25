"""Restarted primal-dual hybrid gradient (PDLP-style) for the thin LPs, on CPU or GPU.

The LP is

    minimize c0 . y   subject to   A y <= b,   y free,

with dual  maximize -b . mu  subject to  A^T mu + c0 = 0,  mu >= 0.  For the thin LP, y is the
certificate (c, h_H, h_V, z), b = -val and mu is the pseudo-measure on words.

The matrix is never formed.  A row has at most 5 + 2 (k - width + 1) entries, all +-1, addressed by
index arrays, so A y is a handful of gathers and A^T mu a handful of scatter-adds; the rows can be
split into *shards* living on different devices (several GPUs), with y replicated.

Algorithm (Applegate et al., "Practical large-scale linear programming using primal-dual hybrid
gradient", 2021; restart rule on the KKT error as in cuPDLP):

* diagonal preconditioning: Ruiz equilibration, then Pock-Chambolle scaling;
* adaptive step size with a primal weight;
* averaging, with restarts to the average (or the current iterate) when the KKT error has fallen
  enough, and a primal-weight update at each restart.

The result is approximate.  Claims must be made through ``ThinLP.certificate_bound`` (value +
largest violation over all rows) or the exact routines in :mod:`gol_density.thin.exact`.
"""
from __future__ import annotations

import math
import time
from dataclasses import dataclass, field

import numpy as np


def _torch():
    try:
        import torch
    except ImportError as e:  # pragma: no cover
        raise ImportError("the pdhg solver needs PyTorch (pip install 'gol-density[gpu]')") from e
    return torch


def pick_devices(spec: str | None = None) -> list[str]:
    """Devices from a spec: None/'auto' (all CUDA devices, else cpu), 'cpu', 'cuda', 'cuda:0,cuda:1'."""
    torch = _torch()
    if spec in (None, "", "auto"):
        n = torch.cuda.device_count() if torch.cuda.is_available() else 0
        return [f"cuda:{i}" for i in range(n)] or ["cpu"]
    if spec == "cuda":
        return [f"cuda:{i}" for i in range(torch.cuda.device_count())]
    return [s.strip() for s in spec.split(",")]


class ThinOperator:
    """Matrix-free A and A^T for a :class:`gol_density.thin.lp.ThinLP`, with diagonal scaling.

    Shards hold contiguous row ranges on their own device.  Vectors over rows (mu, residuals) are
    lists of per-shard tensors; vectors over columns (y) live on the first device.
    """

    def __init__(self, lp, devices=None, dtype=None, shard_rows: int | None = None):
        torch = _torch()
        self.torch = torch
        self.devices = devices or pick_devices()
        self.dtype = dtype or torch.float64
        self.N, self.nv, self.nH, self.nV, self.nZ = lp.N, lp.nv, lp.nH, lp.nV, lp.nZ
        self.rot = lp.rot
        nd = len(self.devices)
        if shard_rows is None:
            shard_rows = -(-lp.N // nd)
        bounds = list(range(0, lp.N, max(1, shard_rows))) + [lp.N]
        self.zoff = 1 + lp.nH + lp.nV
        self.shards = []
        it = torch.int64 if lp.nv >= 2 ** 31 else torch.int32
        zt = torch.int16 if lp.nZ < 2 ** 15 else torch.int32     # rotation orbits are few: 2 bytes each
        for si, (a, b) in enumerate(zip(bounds[:-1], bounds[1:])):
            dev = self.devices[si % nd]
            sh = {"dev": dev, "a": a, "b": b}
            for name, off in (("colL", 1), ("colR", 1), ("colT", 1 + lp.nH), ("colB", 1 + lp.nH)):
                sh[name] = torch.as_tensor(np.asarray(getattr(lp, name)[a:b]) + off, dtype=it, device=dev)
            # signed coefficients of the four key entries: -sL, +sR, +sT, -sB
            for name, sgn in (("sL", -1), ("sR", 1), ("sT", 1), ("sB", -1)):
                sh[name] = torch.as_tensor(sgn * np.asarray(getattr(lp, name)[a:b]), dtype=torch.int8,
                                           device=dev)
            if lp.rot:
                # stored (sub-square, row) so that each sub-square is one contiguous index vector
                for name in ("zpos", "zneg"):
                    z = np.ascontiguousarray(np.asarray(getattr(lp, name)[a:b]).T)
                    sh[name] = torch.as_tensor(z, dtype=zt, device=dev)
            self.shards.append(sh)
        self.dev0 = self.shards[0]["dev"]
        self.b = [torch.as_tensor(-np.asarray(lp.val[sh["a"]:sh["b"]]), dtype=self.dtype, device=sh["dev"])
                  for sh in self.shards]
        self.c0 = torch.zeros(lp.nv, dtype=self.dtype, device=self.dev0)
        self.c0[0] = 1.0
        self.dr = [torch.ones(sh["b"] - sh["a"], dtype=self.dtype, device=sh["dev"]) for sh in self.shards]
        self.dc = torch.ones(lp.nv, dtype=self.dtype, device=self.dev0)

    # ---- unscaled operator -------------------------------------------------------------------
    # Index tensors are int32 (int16 for the rotation orbits) and go straight into index_select and
    # index_add_, one sub-square of the rotation term at a time.  No 8-byte index copies and no
    # (rows x sub-squares) temporaries are made: the peak is a few row-sized vectors.
    def _z(self, sh, name, j):
        return sh[name][j].to(self.torch.int32) + self.zoff

    def A(self, y):
        """A y as a list of per-shard tensors (y on the first device)."""
        res = []
        for sh in self.shards:
            yd = y.to(sh["dev"])
            r = sh["sL"] * yd.index_select(0, sh["colL"])
            r += sh["sR"] * yd.index_select(0, sh["colR"])
            r += sh["sT"] * yd.index_select(0, sh["colT"])
            r += sh["sB"] * yd.index_select(0, sh["colB"])
            r -= yd[0]
            if self.rot:
                for j in range(sh["zpos"].shape[0]):
                    r += yd.index_select(0, self._z(sh, "zpos", j))
                    r -= yd.index_select(0, self._z(sh, "zneg", j))
            res.append(r)
        return res

    def AT(self, mu):
        """A^T mu on the first device (mu: list of per-shard tensors)."""
        torch = self.torch
        out = torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)
        for sh, m in zip(self.shards, mu):
            o = torch.zeros(self.nv, dtype=self.dtype, device=sh["dev"])
            o[0] = -m.sum()
            for cn, sn in (("colL", "sL"), ("colR", "sR"), ("colT", "sT"), ("colB", "sB")):
                o.index_add_(0, sh[cn], sh[sn] * m)
            if self.rot:
                for j in range(sh["zpos"].shape[0]):
                    o.index_add_(0, self._z(sh, "zpos", j), m)
                    o.index_add_(0, self._z(sh, "zneg", j), m, alpha=-1)
            out += o.to(self.dev0)
        return out

    def _abs_stats(self, power: float):
        """Row and column sums of |D_r A D_c|^power over the stored entries (power = inf: maxima).

        Entries that cancel after merging duplicates are counted separately; this only affects the
        preconditioner, not the operator.
        """
        torch = self.torch
        inf = math.isinf(power)
        col = torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)
        rows = []
        for sh, dr in zip(self.shards, self.dr):
            dc = self.dc.to(sh["dev"])
            c = torch.zeros(self.nv, dtype=self.dtype, device=sh["dev"])
            r = torch.zeros_like(dr)

            def acc(idx, coef, r=r, c=c, dr=dr, dc=dc):
                v = dr * dc[idx] * coef
                if inf:
                    torch.maximum(r, v, out=r)
                    c.scatter_reduce_(0, idx, v, reduce="amax", include_self=True)
                else:
                    vp = v ** power
                    r.add_(vp)
                    c.index_add_(0, idx, vp)
            zero = torch.zeros(len(dr), dtype=torch.long, device=sh["dev"])
            acc(zero, torch.ones_like(dr))
            for cn, sn in (("colL", "sL"), ("colR", "sR"), ("colT", "sT"), ("colB", "sB")):
                acc(sh[cn].long(), sh[sn].abs().to(self.dtype))
            if self.rot:
                for j in range(sh["zpos"].shape[0]):
                    zp, zn = self._z(sh, "zpos", j).long(), self._z(sh, "zneg", j).long()
                    live = (zp != zn).to(self.dtype)             # equal indices cancel exactly
                    acc(zp, live)
                    acc(zn, live)
            rows.append(r)
            if inf:
                col = torch.maximum(col, c.to(self.dev0))
            else:
                col += c.to(self.dev0)
        return rows, col

    def precondition(self, ruiz_iters: int = 10, pock_chambolle: bool = True):
        """Choose the diagonal scalings D_r, D_c (Ruiz, then Pock-Chambolle with alpha = 1)."""
        torch = self.torch

        def inv_sqrt(v):
            # rows / columns without entries (forced-zero potentials, cancelling z terms) keep scale 1
            return torch.where(v > 0, 1.0 / torch.sqrt(torch.clamp(v, min=1e-300)), torch.ones_like(v))

        for _ in range(ruiz_iters):
            rows, col = self._abs_stats(math.inf)
            self.dr = [dr * inv_sqrt(r) for dr, r in zip(self.dr, rows)]
            self.dc = self.dc * inv_sqrt(col)
        if pock_chambolle:
            rows, col = self._abs_stats(1.0)
            self.dr = [dr * inv_sqrt(r) for dr, r in zip(self.dr, rows)]
            self.dc = self.dc * inv_sqrt(col)

    # ---- scaled operator: Abar = D_r A D_c, bbar = D_r b, cbar = D_c c0 ----------------------
    def As(self, y):
        return [dr * r for dr, r in zip(self.dr, self.A(self.dc * y))]

    def ATs(self, mu):
        return self.dc * self.AT([dr * m for dr, m in zip(self.dr, mu)])

    def bs(self):
        return [dr * b for dr, b in zip(self.dr, self.b)]

    def cs(self):
        return self.dc * self.c0


class SparseOperator:
    """A general sparse LP for :func:`solve_operator`: minimize c . y subject to A y <= b, y free,
    with A a scipy sparse matrix (one device, torch sparse CSR products).  Used for the strip LPs of
    :mod:`gol_density.strips` (method ``"pdhg"``), whose product graphs outgrow HiGHS."""

    def __init__(self, A, b, c, device=None, dtype=None, lean: bool | None = None, chunk: int = 1 << 27):
        import scipy.sparse as sp
        torch = _torch()
        self.torch = torch
        self.dtype = dtype or torch.float64
        dev = device or pick_devices()[0]
        self.devices = [dev]
        self.dev0 = dev
        A = sp.csr_matrix(A, dtype=np.float64)
        A.sum_duplicates()
        self.N, self.nv = A.shape
        self.shards = [{"dev": dev, "a": 0, "b": self.N}]
        # (2026-12-11) lean storage for the A3 LP (~2e9 nonzeros on one H200): int32 indices, float32
        # coefficients when they are exact in float32 (the folded strip LPs have small integers), and
        # products in chunks of CHUNK nonzeros so the temporaries stay a few GB.  Default: lean above
        # 2^26 nonzeros
        lean = A.nnz > (1 << 26) if lean is None else lean
        small = max(self.N, self.nv) < 2 ** 31
        it = torch.int32 if (lean and small) else torch.int64
        v32 = lean and bool(np.all(A.data.astype(np.float32).astype(np.float64) == A.data))
        self._chunk = chunk if lean else max(1, A.nnz)
        coo = A.tocoo()                       # explicit gathers and scatter-adds (torch's sparse CSR
        self._r = torch.as_tensor(coo.row.astype(np.int32 if it == torch.int32 else np.int64), device=dev)
        self._c = torch.as_tensor(coo.col.astype(np.int32 if it == torch.int32 else np.int64), device=dev)
        del coo
        self._v = torch.as_tensor(A.data.astype(np.float32) if v32 else A.data, device=dev)
        self._absA = None if lean else abs(A)     # (lean: the statistics are computed on the device)
        self.b = [torch.as_tensor(np.asarray(b, dtype=np.float64), dtype=self.dtype, device=dev)]
        self.c0 = torch.as_tensor(np.asarray(c, dtype=np.float64), dtype=self.dtype, device=dev)
        self.dr = [torch.ones(self.N, dtype=self.dtype, device=dev)]
        self.dc = torch.ones(self.nv, dtype=self.dtype, device=dev)

    def reset_scaling(self):
        """Undo precondition() (solve_operator preconditions again on every call)."""
        self.dr = [self.torch.ones(self.N, dtype=self.dtype, device=self.dev0)]
        self.dc = self.torch.ones(self.nv, dtype=self.dtype, device=self.dev0)

    def _spmv(self, out, oi, ii, x):
        """out[oi] += v * x[ii] over the stored entries, in chunks."""
        nnz, ch = self._v.shape[0], self._chunk
        for a in range(0, nnz, ch):
            v = self._v[a:a + ch]
            if v.dtype != self.dtype:
                v = v.to(self.dtype)
            out.index_add_(0, oi[a:a + ch], v * x.index_select(0, ii[a:a + ch]))
        return out

    def A(self, y):
        out = self.torch.zeros(self.N, dtype=self.dtype, device=self.dev0)
        return [self._spmv(out, self._r, self._c, y)]

    def AT(self, mu):
        out = self.torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)
        return self._spmv(out, self._c, self._r, mu[0])

    def _abs_stats(self, power: float):
        if self._absA is None or self._v.dtype != self.dtype or self._chunk < self._v.shape[0]:
            return self._abs_stats_dev(power)
        dr = self.dr[0].cpu().numpy()
        dc = self.dc.cpu().numpy()
        M = self._absA.multiply(dr[:, None]).multiply(dc[None, :]).tocsr()
        if math.isinf(power):
            r = np.asarray(M.max(axis=1).todense()).ravel()
            cc = np.asarray(M.max(axis=0).todense()).ravel()
        else:
            M = M.power(power)
            r = np.asarray(M.sum(axis=1)).ravel()
            cc = np.asarray(M.sum(axis=0)).ravel()
        t = lambda v: self.torch.as_tensor(v, dtype=self.dtype, device=self.dev0)  # noqa: E731
        return [t(r)], t(cc)

    def _abs_stats_dev(self, power: float):
        """As _abs_stats, on the device in chunks (lean storage; no host copies of |A|)."""
        torch = self.torch
        inf = math.isinf(power)
        dr, dc = self.dr[0], self.dc
        row = torch.zeros(self.N, dtype=self.dtype, device=self.dev0)
        col = torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)
        nnz, ch = self._v.shape[0], self._chunk
        for a in range(0, nnz, ch):
            r, c = self._r[a:a + ch].long(), self._c[a:a + ch].long()
            v = self._v[a:a + ch].to(self.dtype).abs() * dr[r] * dc[c]
            if inf:
                row.scatter_reduce_(0, r, v, reduce="amax", include_self=True)
                col.scatter_reduce_(0, c, v, reduce="amax", include_self=True)
            else:
                vp = v ** power
                row.index_add_(0, r, vp)
                col.index_add_(0, c, vp)
        return [row], col

    precondition = ThinOperator.precondition
    As = ThinOperator.As
    ATs = ThinOperator.ATs
    bs = ThinOperator.bs
    cs = ThinOperator.cs


class StripOperator:
    """Matrix-free operator for the uncoupled strip LP of :func:`gol_density.strips.solve_arrays`
    (compute roadmap G.4): rows are product edges plus one final row; every edge row has the fixed
    shape +h(dst) - h(src) [- phi(kk, bot c) + phi(k, top c) - eta]  (step edges; eta only where the
    middle letter has an excess) or [- psi(kk) + psi(k)] (terminal edges), so A y and A^T mu are a
    handful of gathers and scatter-adds over int32 index arrays: about 20 bytes per edge instead of
    about 150 for an explicit sparse matrix.  Columns: 0 eta, 1 C, 2.. h, then phi, then psi.  h(start)
    is pinned by dropping its column (its entries are zero), as in ``strips._pdhg``.

    Arguments: index arrays (numpy) src, dst (vertex ids), cpos, cneg (column of the +1 and -1
    potential entries: phi(k, top c) / phi(kk, bot c) or psi(k) / psi(kk)), heta (bool: row has -eta),
    the right-hand side b, the cost c, and the number of columns."""

    def __init__(self, src, dst, cpos, cneg, heta, b, c, nv, o_h, device=None, dtype=None):
        torch = _torch()
        self.torch = torch
        self.dtype = dtype or torch.float64
        dev = device or pick_devices()[0]
        self.devices, self.dev0 = [dev], dev
        m = len(src)
        self.N, self.nv = m + 1, nv
        self.m = m
        self.shards = [{"dev": dev, "a": 0, "b": self.N}]
        it = torch.int64 if nv >= 2 ** 31 else torch.int32
        t = lambda a: torch.as_tensor(np.asarray(a), dtype=it, device=dev)   # noqa: E731
        self.hs, self.hd = t(np.asarray(src) + o_h), t(np.asarray(dst) + o_h)
        self.cp, self.cn = t(cpos), t(cneg)
        self.he = torch.as_tensor(np.asarray(heta), dtype=torch.bool, device=dev)
        # h(start) = 0: the -h(src) entry of edges leaving the start vertex is dropped
        self.sm = torch.as_tensor(np.asarray(src) != 0, dtype=self.dtype, device=dev)
        self.o_h = o_h
        self.b = [torch.as_tensor(np.asarray(b, dtype=np.float64), dtype=self.dtype, device=dev)]
        self.c0 = torch.as_tensor(np.asarray(c, dtype=np.float64), dtype=self.dtype, device=dev)
        self.dr = [torch.ones(self.N, dtype=self.dtype, device=dev)]
        self.dc = torch.ones(nv, dtype=self.dtype, device=dev)
        self.hterm = o_h + 1                     # final row: -h(terminal) - C <= 0

    def A(self, y):
        g = lambda idx: y.index_select(0, idx.long() if idx.dtype != self.torch.int64 else idx)  # noqa: E731
        r = g(self.hd) - self.sm * g(self.hs) + g(self.cp) - g(self.cn)
        r = r - self.he.to(self.dtype) * y[0]
        last = (-y[self.hterm] - y[1]).reshape(1)
        return [self.torch.cat([r, last])]

    def AT(self, mu):
        torch = self.torch
        mm, ml = mu[0][:self.m], mu[0][self.m]
        out = torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)
        L = lambda idx: idx.long() if idx.dtype != torch.int64 else idx   # noqa: E731
        out.index_add_(0, L(self.hd), mm)
        out.index_add_(0, L(self.hs), -mm * self.sm)
        out.index_add_(0, L(self.cp), mm)
        out.index_add_(0, L(self.cn), -mm)
        out[0] -= (mm * self.he.to(self.dtype)).sum()
        out[self.hterm] -= ml
        out[1] -= ml
        return out

    def _abs_stats(self, power: float):
        torch = self.torch
        inf = math.isinf(power)
        dr, dc = self.dr[0], self.dc
        drm = dr[:self.m]
        L = lambda idx: idx.long() if idx.dtype != torch.int64 else idx   # noqa: E731
        col = torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)
        row = torch.zeros(self.N, dtype=self.dtype, device=self.dev0)
        entries = [(L(self.hd), None), (L(self.hs), self.sm), (L(self.cp), None), (L(self.cn), None)]
        heidx = torch.nonzero(self.he).ravel()
        for idx, mask in entries:
            v = drm * dc[idx]
            if mask is not None:
                v = v * mask
            if inf:
                row[:self.m] = torch.maximum(row[:self.m], v)
                col.scatter_reduce_(0, idx, v, reduce="amax", include_self=True)
            else:
                vp = v ** power
                row[:self.m] += vp
                col.index_add_(0, idx, vp)
        v = drm[heidx] * dc[0]
        if inf:
            row[heidx] = torch.maximum(row[heidx], v)
            col[0] = torch.maximum(col[0], v.max() if len(v) else col[0])
        else:
            row[heidx] += v ** power
            col[0] += (v ** power).sum()
        for j in (self.hterm, 1):
            v = dr[self.m] * dc[j]
            if inf:
                row[self.m] = torch.maximum(row[self.m], v)
                col[j] = torch.maximum(col[j], v)
            else:
                row[self.m] += v ** power
                col[j] += v ** power
        return [row], col

    precondition = ThinOperator.precondition
    As = ThinOperator.As
    ATs = ThinOperator.ATs
    bs = ThinOperator.bs
    cs = ThinOperator.cs


class EpsOperator:
    """The eps-interior LP of S.6c over any single-shard operator ``base`` (min c.y, A y <= b):
    variables (y, s), rows A y + s <= b, objective c.y - sum s, with the box 0 <= s <= eps handled by
    projection in the PDHG step (attributes ``lo``, ``hi``) instead of as 2 N extra rows.  The s block
    of the matrix is the identity, so A and A^T cost one extra vector add.  At an optimum every row
    with slack >= eps at some feasible point has s = eps and the implicit equalities have s = 0
    (2026-12-11)."""

    def __init__(self, base, eps, ylo=None, yhi=None):
        torch = base.torch
        self.torch, self.base, self.eps = torch, base, float(eps)
        self.dtype, self.devices, self.dev0 = base.dtype, base.devices, base.dev0
        assert len(base.shards) == 1
        self.N, self.n0 = base.N, base.nv
        self.nv = self.n0 + self.N
        self.shards = base.shards
        dev, dt = self.dev0, self.dtype
        self.b = base.b
        self.c0 = torch.cat([base.c0, -torch.ones(self.N, dtype=dt, device=dev)])
        inf = float("inf")
        yl = torch.full((self.n0,), -inf, dtype=dt, device=dev) if ylo is None else torch.as_tensor(ylo, dtype=dt, device=dev)
        yh = torch.full((self.n0,), inf, dtype=dt, device=dev) if yhi is None else torch.as_tensor(yhi, dtype=dt, device=dev)
        self.lo = torch.cat([yl, torch.zeros(self.N, dtype=dt, device=dev)])
        self.hi = torch.cat([yh, torch.full((self.N,), self.eps, dtype=dt, device=dev)])
        self.dr = [torch.ones(self.N, dtype=dt, device=dev)]
        self.dc = torch.ones(self.nv, dtype=dt, device=dev)

    def A(self, x):
        return [self.base.A(x[:self.n0])[0] + x[self.n0:]]

    def AT(self, mu):
        return self.torch.cat([self.base.AT(mu), mu[0]])

    def _abs_stats(self, power: float):
        torch = self.torch
        self.base.dr, self.base.dc = self.dr, self.dc[:self.n0]
        rows, col0 = self.base._abs_stats(power)
        v = self.dr[0] * self.dc[self.n0:]
        if math.isinf(power):
            row = torch.maximum(rows[0], v)
            cs = v
        else:
            row = rows[0] + v ** power
            cs = v ** power
        return [row], torch.cat([col0, cs])

    precondition = ThinOperator.precondition
    As = ThinOperator.As
    ATs = ThinOperator.ATs
    bs = ThinOperator.bs
    cs = ThinOperator.cs


def _box(op):
    """(lo, hi) of the operator's primal box in the original scaling, or (None, None) if y is free."""
    lo, hi = getattr(op, "lo", None), getattr(op, "hi", None)
    return lo, hi


def _dual_terms(op, g):
    """With reduced cost g = c + A^T mu and the primal box, the dual residual (the part of g no bound
    multiplier can absorb) and the bound contribution to the dual objective."""
    lo, hi = _box(op)
    if lo is None:
        return g, 0.0
    torch = op.torch
    fl, fh = torch.isfinite(lo), torch.isfinite(hi)
    lam_lo = torch.where(fl, torch.clamp(g, min=0), torch.zeros_like(g))
    lam_hi = torch.where(fh, torch.clamp(-g, min=0), torch.zeros_like(g))
    r = g - lam_lo + lam_hi
    extra = float((torch.where(fl, lo, torch.zeros_like(lo)) * lam_lo).sum()
                  - (torch.where(fh, hi, torch.zeros_like(hi)) * lam_hi).sum())
    return r, extra


def _row_kinds(op):
    """Row functions beyond the plain inequality (single-shard operators only, 2026-12-11):
    ``op.row_eq`` (bool tensor): equality rows, free dual;  ``op.row_eps`` (tensor or None): rows
    carrying the eps-interior term, f(t) = max(t - b, -eps) on t <= b, i.e. the objective
    -sum min(slack, eps) without slack variables (dual in [0, inf), f*(mu) = mu b + eps (1 - mu)^+)."""
    return getattr(op, "row_eq", None), getattr(op, "row_eps", None)


def _make_dual_prox(op):
    """The dual step mu <- prox_{sigma f*}(mu + sigma A ybar) in the scaled coordinates."""
    torch = op.torch
    eq, re = _row_kinds(op)
    if eq is None and re is None:
        return lambda mus, ay, b, sigma: [torch.clamp(m + sigma * (r - bb), min=0) for m, r, bb in zip(mus, ay, b)]
    assert len(op.dr) == 1
    dr = op.dr[0]
    eps_s = dr * re if re is not None else None
    cap = 1.0 / dr
    re_on = (re > 0) if (re is not None and not isinstance(re, float)) else None

    def prox(mus, ay, b, sigma):
        v = mus[0] + sigma * ay[0]
        w2 = v - sigma * b[0]
        out = torch.clamp(w2, min=0)
        if re is not None:
            w1 = w2 + sigma * eps_s
            pe = torch.maximum(torch.minimum(torch.clamp(w1, min=0), cap), w2)
            out = pe if re_on is None else torch.where(re_on, pe, out)
        if eq is not None:
            out = torch.where(eq, w2, out)
        return [out]
    return prox


def _row_kkt_terms(op, ay, mu):
    """(primal violation norm, primal objective term, dual objective term) of the rows, original scaling."""
    torch = op.torch
    eq, re = _row_kinds(op)
    if eq is None and re is None:
        pres = math.sqrt(sum(float(torch.clamp(r - bb, min=0).pow(2).sum()) for r, bb in zip(ay, op.b)))
        return pres, 0.0, -_dot(op.b, mu)
    r, bb, m = ay[0], op.b[0], mu[0]
    viol = torch.clamp(r - bb, min=0)
    if eq is not None:
        viol = torch.where(eq, (r - bb).abs(), viol)
    pres = float(torch.linalg.norm(viol))
    pt, dt = 0.0, -float((bb * m).sum())
    if isinstance(re, float):
        pt = float(torch.clamp(r - bb, min=-re).sum())
        dt -= re * float(torch.clamp(1 - m, min=0).sum())
    elif re is not None:
        on = re > 0
        pt = float(torch.where(on, torch.maximum(r - bb, -re), torch.zeros_like(r)).sum())
        dt -= float(torch.where(on, re * torch.clamp(1 - m, min=0), torch.zeros_like(m)).sum())
    return pres, pt, dt


def _dot(a, b):
    return sum(float((x * y).sum()) for x, y in zip(a, b))


def _norm2(a):
    return sum(float((x * x).sum()) for x in a)


@dataclass
class PDHGResult:
    y: np.ndarray
    mu: np.ndarray
    primal_obj: float
    dual_obj: float
    kkt: float
    iterations: int
    restarts: int
    seconds: float
    converged: bool
    history: list = field(default_factory=list)
    omega: float = 1.0                  #: primal weight at the end (to resume with ``omega0``)
    timed_out: bool = False
    eta: float = 1.0                    #: step size at the end (to resume with ``eta0``)


def solve_operator(op: ThinOperator, tol: float = 1e-8, max_iter: int = 200000, check_every: int = 64,
                   y0=None, mu0=None, verbose: bool = False, log=None, time_limit: float | None = None,
                   ruiz_iters: int = 10, log_every: float = 900.0, checkpoint=None,
                   checkpoint_every: float = 3600.0, omega0: float | None = None,
                   it0: int = 0, eta0: float | None = None, eta_cap: float | None = None,
                   monitor=None, monitor_every: int = 4096) -> PDHGResult:
    """Run restarted PDHG on a preconditioned operator.

    Stops when the relative KKT error (primal residual, dual residual and gap, each relative to the
    data norms, measured in the original scaling) is below ``tol``, or after ``time_limit`` seconds
    (counted from the call) with the best iterate seen at the last check.

    ``verbose`` prints every check; ``log`` (a callable) receives a progress line at most every
    ``log_every`` seconds.  ``checkpoint(y, mu, info)``, if given, is called with the iterate in the
    original scaling at most every ``checkpoint_every`` seconds; passing that ``y``, ``mu`` and
    ``info["omega"]``, ``info["iterations"]``, ``info["eta"]`` back as ``y0``, ``mu0``, ``omega0``,
    ``it0``, ``eta0`` resumes from it as from a restart (2026-12-01: before, the iteration count and
    the step size started over, so the first thousands of iterations after each resume restarted
    every 64 iterations and re-estimated the primal weight from those short windows; on the 3x12 LP
    the KKT error grew after every resume).  ``eta_cap`` bounds the adaptive step: without it, steps
    with a zero dual move (all constraints slack) let the step grow without bound, which overflowed on
    the coupled strip LPs (2026-12-04); the default (None) keeps the old behaviour.

    An operator with attributes ``lo``, ``hi`` (tensors, original scaling, +-inf allowed) has its
    primal iterate projected onto that box (:class:`EpsOperator`).  ``monitor(y, it)`` is called with
    the current candidate (original scaling) every ``monitor_every`` iterations.
    """
    torch = op.torch
    t0 = time.time()
    op.precondition(ruiz_iters)
    b, c = op.bs(), op.cs()
    dev0, dt = op.dev0, op.dtype
    blo, bhi = _box(op)
    dprox = _make_dual_prox(op)
    if blo is not None:
        slo, shi = blo / op.dc, bhi / op.dc
        proj = lambda v: torch.minimum(torch.maximum(v, slo), shi)   # noqa: E731
    else:
        proj = lambda v: v   # noqa: E731
    # scaled iterates: original y = D_c ys, original mu = D_r mus
    ys = proj(torch.zeros(op.nv, dtype=dt, device=dev0)) if y0 is None else \
        proj(torch.as_tensor(y0, dtype=dt, device=dev0) / op.dc)
    if mu0 is None:
        mus = [torch.zeros_like(x) for x in b]
    else:
        mus = [torch.as_tensor(mu0[sh["a"]:sh["b"]], dtype=dt, device=sh["dev"]) / dr
               for sh, dr in zip(op.shards, op.dr)]
    nb = math.sqrt(sum(float((x * x).sum()) for x in op.b))
    nc = float(torch.linalg.norm(op.c0))

    def kkt(ysc, musc):
        """Relative KKT error of a scaled iterate, in the original scaling."""
        y = op.dc * ysc
        mu = [dr * m for dr, m in zip(op.dr, musc)]
        ay = op.A(y)
        pres, pt, dt_ = _row_kkt_terms(op, ay, mu)
        rd, extra = _dual_terms(op, op.c0 + op.AT(mu))
        dres = float(torch.linalg.norm(rd))
        pobj = float((op.c0 * y).sum()) + pt      # = y[0] for the thin LPs (c0 = e_0)
        dobj = dt_ + extra
        gap = abs(pobj - dobj)
        rel = max(pres / (1 + nb), dres / (1 + nc), gap / (1 + abs(pobj) + abs(dobj)))
        return rel, pobj, dobj, pres, dres

    # step size and primal weight
    eta = float(eta0) if eta0 else 1.0     # the scaled matrix has entries of modulus at most 1
    nbs = math.sqrt(_norm2(b))
    ncs = float(torch.linalg.norm(c))
    omega = ncs / nbs if nbs > 0 and ncs > 0 else 1.0
    if omega0:
        omega = float(omega0)
    t_log = t_ckpt = time.time()
    it_log = 0
    ATmu = op.ATs(mus)
    y_avg = torch.zeros_like(ys)
    mu_avg = [torch.zeros_like(m) for m in mus]
    wsum = 0.0
    y_last, mu_last = ys.clone(), [m.clone() for m in mus]
    kkt_last = kkt(ys, mus)[0]
    kkt_prev_cand = float("inf")
    it = it_restart = int(it0)
    restarts = 0
    hist = []
    converged = timed_out = False
    while it < max_iter:
        # one adaptive step
        while True:
            tau, sigma = eta / omega, eta * omega
            y_new = proj(ys - tau * (c + ATmu))
            ay = op.As(2 * y_new - ys)
            mu_new = dprox(mus, ay, b, sigma)
            dy = y_new - ys
            dmu = [mn - m for mn, m in zip(mu_new, mus)]
            ATdmu = op.ATs(dmu)
            inter = abs(float((dy * ATdmu).sum()))
            nz = omega * float((dy * dy).sum()) + _norm2(dmu) / omega
            eta_max = nz / (2 * inter) if inter > 0 else float("inf")
            it += 1
            eta_new = min((1 - (it + 1) ** -0.3) * eta_max, (1 + (it + 1) ** -0.6) * eta)
            if eta_cap is not None:         # no curvature seen (zero dual step): keep the step finite
                eta_new = min(eta_new, eta_cap)
            ok = eta <= eta_max
            eta_used = eta
            eta = eta_new if math.isfinite(eta_new) else eta
            if ok:
                break
        ys, mus = y_new, mu_new
        ATmu = ATmu + ATdmu
        y_avg += eta_used * ys
        for ma, m in zip(mu_avg, mus):
            ma += eta_used * m
        wsum += eta_used
        if it % check_every and it < max_iter:
            continue
        ya = y_avg / wsum
        ma = [m / wsum for m in mu_avg]
        k_cur = kkt(ys, mus)
        k_avg = kkt(ya, ma)
        use_avg = k_avg[0] < k_cur[0]
        k_c = k_avg if use_avg else k_cur
        if monitor is not None and it // monitor_every != (it - check_every) // monitor_every:
            monitor((op.dc * (ya if use_avg else ys)).detach().cpu().numpy(), it)
        hist.append((it, k_c[0], k_c[1], k_c[2], time.time() - t0))
        now = time.time()
        if verbose or (log and (now - t_log >= log_every or k_c[0] <= tol)):
            rate = (now - t_log) / max(1, it - it_log)
            msg = (f"  pdhg it {it:7d}  kkt {k_c[0]:.2e}  primal {k_c[1]:.9f}  dual {k_c[2]:.9f}  "
                   f"pres {k_c[3]:.1e} dres {k_c[4]:.1e}  eta {eta:.2e} omega {omega:.2e}  "
                   f"restarts {restarts}  {rate:.3f}s/it  {now - t0:.0f}s")
            if verbose:
                print(msg, flush=True)
            if log:
                log(msg)
            t_log, it_log = now, it
        if checkpoint is not None and k_c[0] > tol and now - t_ckpt >= checkpoint_every:
            yc, mc = (ya, ma) if use_avg else (ys, mus)
            checkpoint((op.dc * yc).detach().cpu().numpy(),
                       np.concatenate([(dr * m).detach().cpu().numpy() for dr, m in zip(op.dr, mc)]),
                       {"iterations": it, "kkt": k_c[0], "primal": k_c[1], "dual": k_c[2], "omega": omega,
                        "eta": eta, "seconds": now - t0})
            t_ckpt = time.time()
        if k_c[0] <= tol:
            if use_avg:
                ys, mus = ya, ma
            converged = True
            break
        if time_limit and time.time() - t0 > time_limit:
            if use_avg:
                ys, mus = ya, ma
            timed_out = True
            break
        do_restart = (k_c[0] <= 0.2 * kkt_last
                      or (k_c[0] <= 0.8 * kkt_last and k_c[0] > kkt_prev_cand)
                      or (it - it_restart) >= 0.36 * it)
        kkt_prev_cand = k_c[0]
        if do_restart:
            if use_avg:
                ys, mus = ya, [m.clone() for m in ma]
                ATmu = op.ATs(mus)
            dyn = float(torch.linalg.norm(ys - y_last))
            dmn = math.sqrt(sum(float((m - ml).pow(2).sum()) for m, ml in zip(mus, mu_last)))
            if dyn > 1e-12 and dmn > 1e-12:
                omega = math.exp(0.5 * math.log(dmn / dyn) + 0.5 * math.log(omega))
            y_last, mu_last = ys.clone(), [m.clone() for m in mus]
            kkt_last = k_c[0]
            kkt_prev_cand = float("inf")
            y_avg.zero_()
            for m in mu_avg:
                m.zero_()
            wsum = 0.0
            it_restart = it
            restarts += 1
    y = (op.dc * ys).detach().cpu().numpy()
    mu = np.concatenate([(dr * m).detach().cpu().numpy() for dr, m in zip(op.dr, mus)])
    k_fin = kkt(ys, mus)
    return PDHGResult(y, mu, k_fin[1], k_fin[2], k_fin[0], it, restarts, time.time() - t0, converged, hist,
                      omega, timed_out, eta)


def spectral_norm(op: ThinOperator, iters: int = 40, seed: int = 0) -> float:
    """||D_r A D_c||_2 by power iteration on the scaled operator (an overestimate by at most a few
    per cent after 40 steps on these matrices; the caller keeps a margin)."""
    torch = op.torch
    g = torch.Generator(device="cpu").manual_seed(seed)
    v = torch.randn(op.nv, generator=g, dtype=op.dtype).to(op.dev0)
    v /= torch.linalg.norm(v)
    s = 1.0
    for _ in range(iters):
        w = op.ATs(op.As(v))
        s = float(torch.linalg.norm(w))
        v = w / s
    return math.sqrt(s)


def solve_operator_halpern(op: ThinOperator, tol: float = 1e-8, max_iter: int = 200000,
                           check_every: int = 64, y0=None, mu0=None, verbose: bool = False, log=None,
                           time_limit: float | None = None, ruiz_iters: int = 10,
                           log_every: float = 900.0, checkpoint=None, checkpoint_every: float = 3600.0,
                           omega0: float | None = None, it0: int = 0, eta0: float | None = None,
                           reflection: float = 1.0, step_margin: float = 0.95,
                           monitor=None, monitor_every: int = 4096, omega_min: float = 0.0) -> PDHGResult:
    """Reflected restarted Halpern PDHG (as in cuPDLP+, Lu and Yang 2025), same interface and result
    as :func:`solve_operator`.

    With T the PDHG map at constant step eta = step_margin / ||Abar||_2 (tau = eta / omega,
    sigma = eta * omega) and anchor z0, the iteration is
    z_{k+1} = (k+1)/(k+2) ((1 + r) T(z_k) - r z_k) + 1/(k+2) z0 with reflection r.
    The restart is driven by the fixed-point residual ||z - T(z)||_omega: restart when it has fallen
    to 0.2 of its value at the last restart, or to 0.8 and is rising, or after 36% of all iterations.
    At a restart the anchor becomes T(z), and the primal weight is updated from the anchor movement.
    The KKT error and checkpoints use T(z).  A checkpoint resumes as a restart (``it0``, ``omega0``;
    ``eta0`` is ignored, the step is recomputed).  On the A3 3x8 LP: KKT 1e-9 in 7 744 iterations,
    where the averaging scheme had not reached 1e-3 after 4 000 (2026-12-01).
    ``omega_min`` (2026-12-24): a floor for the primal weight; on the large strip LPs it collapses in the first
    restarts (1e-6 and below) and then needs tens of thousands of iterations to come back.  A floor that is too high
    is as bad: with 435 M rows 1e-4 left KKT 0.27 after 4 900 iterations, 8e-6 gave 0.006.
    """
    torch = op.torch
    t0 = time.time()
    op.precondition(ruiz_iters)
    b, c = op.bs(), op.cs()
    dev0, dt = op.dev0, op.dtype
    blo, bhi = _box(op)
    dprox = _make_dual_prox(op)
    if blo is not None:
        slo, shi = blo / op.dc, bhi / op.dc
        proj = lambda v: torch.minimum(torch.maximum(v, slo), shi)   # noqa: E731
    else:
        proj = lambda v: v   # noqa: E731
    y = proj(torch.zeros(op.nv, dtype=dt, device=dev0) if y0 is None else torch.as_tensor(y0, dtype=dt, device=dev0) / op.dc)
    if mu0 is None:
        mu = [torch.zeros_like(x) for x in b]
    else:
        mu = [torch.as_tensor(mu0[sh["a"]:sh["b"]], dtype=dt, device=sh["dev"]) / dr
              for sh, dr in zip(op.shards, op.dr)]
    nb = math.sqrt(sum(float((x * x).sum()) for x in op.b))
    nc = float(torch.linalg.norm(op.c0))

    def kkt(ysc, musc):
        yy = op.dc * ysc
        mm = [dr * m for dr, m in zip(op.dr, musc)]
        ay = op.A(yy)
        pres, pt, dt_ = _row_kkt_terms(op, ay, mm)
        rd, extra = _dual_terms(op, op.c0 + op.AT(mm))
        dres = float(torch.linalg.norm(rd))
        pobj = float((op.c0 * yy).sum()) + pt
        dobj = dt_ + extra
        gap = abs(pobj - dobj)
        return max(pres / (1 + nb), dres / (1 + nc), gap / (1 + abs(pobj) + abs(dobj))), pobj, dobj, pres, dres

    eta = step_margin / spectral_norm(op)
    nbs = math.sqrt(_norm2(b))
    ncs = float(torch.linalg.norm(c))
    omega = float(omega0) if omega0 else (ncs / nbs if nbs > 0 and ncs > 0 else 1.0)
    rho = float(reflection)
    ATmu = op.ATs(mu)
    ya, mua, ATmua = y.clone(), [m.clone() for m in mu], ATmu.clone()      # anchor
    it = it_restart = int(it0)
    k = restarts = 0
    r0, r_prev = None, float("inf")
    hist = []
    converged = timed_out = False
    t_log = t_ckpt = time.time()
    it_log = it
    yt, mut = y, mu
    k_c = kkt(y, mu)
    while it < max_iter:
        tau, sigma = eta / omega, eta * omega
        yt = proj(y - tau * (c + ATmu))
        ay = op.As(2 * yt - y)
        mut = dprox(mu, ay, b, sigma)
        del ay
        ATmut = op.ATs(mut)
        it += 1
        if it % check_every == 0 or it >= max_iter:
            dy = yt - y
            rfp = math.sqrt(omega * float((dy * dy).sum())
                            + sum(float((a - m).pow(2).sum()) for a, m in zip(mut, mu)) / omega)
            del dy
            k_c = kkt(yt, mut)
            if monitor is not None and it // monitor_every != (it - check_every) // monitor_every:
                monitor((op.dc * yt).detach().cpu().numpy(), it)
            now = time.time()
            hist.append((it, k_c[0], k_c[1], k_c[2], now - t0))
            if verbose or (log and (now - t_log >= log_every or k_c[0] <= tol)):
                rate = (now - t_log) / max(1, it - it_log)
                msg = (f"  halpern it {it:7d}  kkt {k_c[0]:.2e}  primal {k_c[1]:.9f}  dual {k_c[2]:.9f}  "
                       f"pres {k_c[3]:.1e} dres {k_c[4]:.1e}  eta {eta:.2e} omega {omega:.2e}  "
                       f"restarts {restarts}  {rate:.3f}s/it  {now - t0:.0f}s")
                if verbose:
                    print(msg, flush=True)
                if log:
                    log(msg)
                t_log, it_log = now, it
            if checkpoint is not None and k_c[0] > tol and now - t_ckpt >= checkpoint_every:
                checkpoint((op.dc * yt).detach().cpu().numpy(),
                           np.concatenate([(dr * m).detach().cpu().numpy() for dr, m in zip(op.dr, mut)]),
                           {"iterations": it, "kkt": k_c[0], "primal": k_c[1], "dual": k_c[2], "omega": omega,
                            "eta": eta, "seconds": now - t0, "algorithm": "halpern"})
                t_ckpt = time.time()
            if k_c[0] <= tol:
                converged = True
                break
            if time_limit and time.time() - t0 > time_limit:
                timed_out = True
                break
            if r0 is None:
                r0 = rfp
            restart = (rfp <= 0.2 * r0 or (rfp <= 0.8 * r0 and rfp > r_prev)
                       or (it - it_restart) >= 0.36 * it)
            r_prev = rfp
            if restart:
                dyn = float(torch.linalg.norm(yt - ya))
                dmn = math.sqrt(sum(float((a - m).pow(2).sum()) for a, m in zip(mut, mua)))
                if dyn > 1e-12 and dmn > 1e-12:
                    omega = math.exp(0.5 * math.log(dmn / dyn) + 0.5 * math.log(omega))
                    omega = max(omega, omega_min)
                y, mu, ATmu = yt, mut, ATmut
                ya, mua, ATmua = y.clone(), [m.clone() for m in mu], ATmu.clone()
                k, it_restart, r0, r_prev = 0, it, None, float("inf")
                restarts += 1
                continue
        a1, a0 = (k + 1) / (k + 2), 1.0 / (k + 2)
        y = a1 * ((1 + rho) * yt - rho * y) + a0 * ya
        mu = [a1 * ((1 + rho) * mt - rho * m) + a0 * m0 for mt, m, m0 in zip(mut, mu, mua)]
        ATmu = a1 * ((1 + rho) * ATmut - rho * ATmu) + a0 * ATmua
        k += 1
    yo = (op.dc * yt).detach().cpu().numpy()
    muo = np.concatenate([(dr * m).detach().cpu().numpy() for dr, m in zip(op.dr, mut)])
    return PDHGResult(yo, muo, k_c[1], k_c[2], k_c[0], it, restarts, time.time() - t0, converged, hist,
                      omega, timed_out, eta)


def solve_thin(lp, tol: float = 1e-8, max_iter: int = 200000, devices=None, dtype=None,
               shard_rows: int | None = None, verbose: bool = False, time_limit: float | None = None,
               y0=None, mu0=None, check_every: int = 64, log=None, log_every: float = 900.0,
               checkpoint=None, checkpoint_every: float = 3600.0, omega0: float | None = None,
               it0: int = 0, eta0: float | None = None, algorithm: str = "average"):
    """Solve a ThinLP with PDHG and wrap the result as a :class:`gol_density.thin.solve.Solution`."""
    from .thin.solve import Solution

    torch = _torch()
    if isinstance(devices, str) or devices is None:
        devices = pick_devices(devices)
    if dtype is None:
        dtype = torch.float32 if any(d.startswith("mps") for d in devices) else torch.float64
    op = ThinOperator(lp, devices, dtype, shard_rows)
    fn = solve_operator_halpern if algorithm == "halpern" else solve_operator
    res = fn(op, tol=tol, max_iter=max_iter, verbose=verbose, time_limit=time_limit,
                         y0=y0, mu0=mu0, check_every=check_every, log=log, log_every=log_every,
                         checkpoint=checkpoint, checkpoint_every=checkpoint_every, omega0=omega0,
                         it0=it0, eta0=eta0)
    mu = np.maximum(res.mu, 0)
    if mu.sum() > 0:
        mu = mu / mu.sum()
    y = res.y.astype(np.float64)
    status = "Converged" if res.converged else ("TimeLimit" if res.timed_out else "IterationLimit")
    sol = Solution(float(y[0]), y, mu, status, res.seconds,
                   info={"iterations": res.iterations, "restarts": res.restarts, "kkt": res.kkt,
                         "dual_obj": res.dual_obj, "devices": devices, "omega": res.omega, "eta": res.eta,
                         "algorithm": algorithm,
                         "mu_raw": res.mu})
    sol.bound, sol.max_violation = lp.certificate_bound(y)
    return sol
