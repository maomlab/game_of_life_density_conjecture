"""The LP of search/strip_implicit_lp.py for tables whose rows do not fit on the card even at 5 bytes each (2026-12-27; BIG=1, or by itself when they do not fit).

As FL.solve_rows: the LP is solved on the nearly tight rows and those with a multiplier, all rows are looked at now and then, and violated ones join.  Here the full table stays in the
computer's memory (files mapped from disk) and goes through the card in pieces of CHUNK rows, so the card holds only the vertices of the full table (h) and the smaller LP.
A piece starts at a multiple of 256 rows, the tile of csrc/implicit_rows.cu, whose sweep reads vertex numbers of the full table from `vt`: the kernel is the same, and so are its results."""
import ctypes
import os
import time

import numpy as np

import strip_fast_lp as FL

CHUNK = int(float(os.environ.get('BIG_CHUNK', str(1 << 27))))
assert CHUNK % FL.TILE == 0


class BigOp(FL.FastOp):
    """All rows, streamed.  Of the sweeps: ATMU (multipliers given by the caller, or 1), VIOL, GROW, and RESID through residual_pieces()."""

    def load_rows(self, ed, first):
        torch = self.torch
        self.hc, self.hdst, self.first, self.hkey = ed['c'], ed['dst'], np.append(first, self.N), ed['key']
        self.key = torch.as_tensor(self.hkey.view(np.int64), device=self.dev)
        self.hist = self.hhist = None                        # the blocks of the tie come after the first sweep

    def row_arrays(self, parked):
        self.m = self.ma = self.s = self.cc = self.dst = None

    def ones(self):
        self.mu = None                                       # what ATMU reads: None = 1 on every row

    drop_ones = ones

    def finish(self, parked):
        """Nothing a column stays on the card: this operator does not iterate."""
        self.dc = self.g = None
        self.hhist = self.hist.cpu() if self.tw else None
        self.idle()

    def idle(self):
        self.key = self.hist = None
        self.rows.key = self.rows.hist = None
        self.torch.cuda.empty_cache()

    def wake(self):
        if self.key is None:
            self.key = self.torch.as_tensor(self.hkey.view(np.int64), device=self.dev)
            self.rows.key = self.key.data_ptr()
            if self.hhist is not None:
                self.hist = self.hhist.to(self.dev)
                self.rows.hist = self.hist.data_ptr()

    def piece(self, a, b):
        """Rows a..b-1 on the card: letters with the flag of a vertex' first row, targets, and the vertices that start there (first, last + 1)."""
        t = self.torch
        up = lambda x: t.from_numpy(np.array(x[a:b])).to(self.dev)   # noqa: E731
        c, d = up(self.hc), up(self.hdst)
        i, j = np.searchsorted(self.first[:-1], [a, b])
        c[t.from_numpy(self.first[i:j] - a).to(self.dev)] |= 128
        return c, d, int(i), int(j)

    def pieces(self):
        for a in range(0, self.N, CHUNK):
            b = min(self.N, a + CHUNK)
            yield (a, b) + self.piece(a, b)

    def sweep(self, mode, h, P, G, gh=None, st=None, hT=None, PT=None, GT=None, stats=None):
        assert mode in (FL.ATMU, FL.VIOL, FL.GROW)
        self.wake()
        if mode == FL.ATMU:
            self.gP.zero_(), self.gG.zero_()
        for a, b, c, d, _, _ in self.pieces():
            m = None
            if mode == FL.ATMU:
                m = self.torch.ones(b - a, dtype=self.torch.float32, device=self.dev) if self.mu is None else self.torch.from_numpy(np.array(self.mu[a:b], dtype=np.float32)).to(self.dev)
            self.run(mode, a, b, c, d, m, h, P, G, gh, stats)
            del c, d, m

    def run(self, mode, a, b, c, d, m, h, P, G, gh, stats=None):
        p = lambda t: ctypes.c_void_p(t.data_ptr() if t is not None else None)   # noqa: E731
        z, vt = p(None), ctypes.c_void_p(self.vt.data_ptr() + 4 * (a // FL.TILE))
        rows = FL.Rows(self.rows.nv, b - a, p(self.key), p(c), p(d), vt, p(self.top), p(self.tb), p(m), z, z, p(self.hist))
        r = self.lib.rows_sweep(mode, ctypes.byref(rows), ctypes.byref(FL.Step(0, 0, 0, 0, 0)), p(h), p(P), p(G), z, z, z, p(gh), p(self.gP), p(self.gG), p(stats))
        assert r == 0

    def residual_pieces(self, y):
        """(a, b, letters, targets, first vertex that starts there, last + 1, residuals), piece by piece."""
        self.wake()
        t = self.torch
        h, P, G = self.expand(t.as_tensor(y, dtype=t.float64, device=self.dev))
        for a, b, c, d, i, j in self.pieces():
            r = t.empty(b - a, dtype=t.float32, device=self.dev)
            self.run(FL.RESID, a, b, c, d, None, h, P, G, r)
            yield a, b, c, d, i, j, r

    def window_mass(self, mu):
        t = self.torch
        self.mu = mu
        gh = t.zeros(self.nh, dtype=t.float64, device=self.dev)
        self.sweep(FL.ATMU, None, None, None, gh)
        self.mu = None
        return self.window_sums()


def take(x, pick):
    return np.concatenate([x[a:a + CHUNK][pick[a:a + CHUNK]] for a in range(0, len(x), CHUNK)])


def put(x, pick, v):
    o = 0
    for a in range(0, len(x), CHUNK):
        p = pick[a:a + CHUNK]
        n = int(np.count_nonzero(p))
        x[a:a + CHUNK][p] = v[o:o + n]
        o += n
    assert o == len(v)


def choose(op, y, th, keep, room, cap):
    """The rows of keep(a, b, residuals on the card) -> mask on the card, and those with slack < th (less if more than room(rows kept) of them, FL.slack_bound).  Returns (mask of all rows, th)."""
    t = op.torch
    neg = [-th * 0.7 ** i for i in range(20)]
    grid = np.array(neg + [0.0] + list(np.geomspace(1e-7, 1e4, 400)))        # thresholds at which rows above are counted; increasing
    g = t.as_tensor(grid, dtype=t.float32, device=op.dev)
    cnt, kept, top, pick = np.zeros(len(grid) + 1, dtype=np.int64), 0, 0.0, np.zeros(op.N, dtype=bool)
    out = t.from_numpy(pick)
    for a, b, c, d, i, j, r in op.residual_pieces(y):
        cnt += sum(t.bincount(t.bucketize(x, g), minlength=len(grid) + 1) for x in r.split(1 << 25)).cpu().numpy()       # bucket k: grid[k-1] < x <= grid[k]
        top = max(top, float(r.max()))
        m = keep(a, b, r)
        kept += FL.count(m)
        out[a:b] = (m | (r > -th)).cpu()
        del c, d, r, m
    more = cnt[::-1].cumsum()[::-1]                                          # more[k + 1]: rows with residual > grid[k]
    n = kept
    if n > cap:
        raise MemoryError(f'{n} rows kept, room for {cap}')
    above = lambda x: int(more[min(np.searchsorted(grid, x, side='right'), len(grid))])   # noqa: E731    (rounded up to the grid below: never too few)
    best = FL.slack_bound(above, th, int(room(n)), top)
    if best < 0:                                                             # the grid point at or above it
        best = -float(grid[min(np.searchsorted(grid, -best * (1 - 1e-9)), len(grid) - 1)])
    if best != th:
        for a, b, c, d, i, j, r in op.residual_pieces(y):
            out[a:b] = (keep(a, b, r) | (r > -best)).cpu()
            del c, d, r
    return pick, best


def sub_table(op, pick):
    """The chosen rows as edge arrays of their own, for a FastOp on them alone (FL.sub_edges).  Returns (ed, the vertices: those with rows first)."""
    t = op.torch
    deg, used, cs, ds = t.zeros(op.nh, dtype=t.int32, device=op.dev), t.zeros(op.nh, dtype=t.bool, device=op.dev), [], []
    for a, b, c, d, i, j in op.pieces():
        m = t.from_numpy(pick[a:b]).to(op.dev)
        v = t.cumsum((c & 128) != 0, 0, dtype=t.int32)[m]                    # 0: the vertex that began before this piece
        v += i - 1
        deg.index_add_(0, v, t.ones_like(v))
        d = d[m]
        used[d] = True
        cs.append((c[m] & 127).cpu().numpy()), ds.append(d.cpu().numpy())
        del c, d, m, v
    src = t.nonzero(deg > 0).ravel()
    ids = t.cat([src, t.nonzero(used & (deg == 0)).ravel()])
    at = t.full((op.nh,), -1, dtype=t.int32, device=op.dev)
    at[ids] = t.arange(len(ids), dtype=t.int32, device=op.dev)
    dst = np.concatenate([at[t.from_numpy(x).to(op.dev)].cpu().numpy() for x in ds])
    dg, idc = deg[ids].cpu().numpy(), ids.cpu().numpy()
    del deg, used, at, src, ids
    return dict(key=np.asarray(op.hkey)[idc], deg=dg.astype(np.uint8), c=np.concatenate(cs), dst=dst), idc


def solve_big(op, ed, tab, W, theta, tol=1e-6, max_iter=300000, y0=None, mu0=None, mux0=None, omega0=None, omega_min=0.0, it0=0, log=print, log_every=300.0, checkpoint=None, checkpoint_every=1800.0, step=2500):
    """FL.solve_rows with a BigOp."""
    torch, t0 = op.torch, time.time()
    assert not op.bounds
    y, it, om = np.array(y0, dtype=np.float64), int(it0), omega0
    mu = np.zeros(op.N, dtype=np.float32) if mu0 is None else np.asarray(mu0, dtype=np.float32)
    if mu0 is not None:
        mu = mu if mu.flags.writeable else mu.copy()
        np.maximum(mu, 0, out=mu)
    op.idle()
    cap = max(1 << 20, int((torch.cuda.get_device_properties(op.dev).total_memory * 0.94 - torch.cuda.memory_allocated(op.dev) - 60 * op.nv - 1e9) / 17))
    if 'ROWGEN_CAP' in os.environ:
        cap = min(cap, int(float(os.environ['ROWGEN_CAP'])))
    room = lambda n: min(0.8 * cap, cap - n)                                 # noqa: E731
    card = lambda x: torch.from_numpy(x).to(op.dev)                          # noqa: E731
    with_mu = lambda a, b, r: card(mu[a:b] > 0)                              # noqa: E731

    def old_rows(old, n):
        """What stays of the n old rows: all of them, or if they fill more than 0.7 of the card, those with a multiplier or slack below a bound that leaves 0.6 of it
        (2026-12-27: rows dropped only for having no multiplier came back at once, and the LP swung between 50 and 500 million rows)."""
        if n <= 0.7 * cap:
            return lambda a, b, r: card(old[a:b])
        grid = torch.linspace(-1.0, 0.0, 201, device=op.dev, dtype=torch.float32)                       # slack in steps of 0.005
        cnt = np.zeros(202, dtype=np.int64)
        for a, b, c, d, i, j, r in op.residual_pieces(y):
            m = card(old[a:b] & ~(mu[a:b] > 0))
            cnt += sum(torch.bincount(torch.bucketize(x, grid), minlength=202) for x in r[m].split(1 << 25)).cpu().numpy() if bool(m.any()) else 0
            del c, d, r, m
        more = cnt[::-1].cumsum()[::-1][1:]                                  # more[k]: old rows without a multiplier and with residual > grid[k]
        left = 0.6 * cap - int(np.count_nonzero(mu))
        k = min(int(np.argmax(more <= left)) if (more <= left).any() else 200, 200)
        low = float(grid[k])
        return lambda a, b, r: card(old[a:b]) & (card(mu[a:b] > 0) | (r > low))
    pick, th = choose(op, y, theta, with_mu, room, cap)
    if th < 0:
        log(f'  rows: more violated rows than the card holds; those violated by more than {-th:.2g} join')
    o2, t_ck, res, extra = None, time.time(), None, 0
    while True:
        if o2 is None:
            sub, ids = sub_table(op, pick)
            op.idle()
            n = len(sub['c'])
            o2 = FL.FastOp(sub, tab, W, op.dev)
            to = np.searchsorted(op.full[0], o2.full[0])
            assert (op.full[0][to] == o2.full[0]).all() and o2.nu == op.nu
            assert (o2.tid == op.tid).all() if op.tw else True
            del sub
            log(f'  rows: slack < {th:.2g}: {n} of {op.N} in the LP ({n / op.N:.3f}; room for {cap}), {len(ids)} vertices, {len(to)} phi columns; {torch.cuda.memory_allocated(op.dev) / 1e9:.1f} GB  {time.time() - t0:.0f}s')
        o2.s.fill_(1), o2.dc.fill_(1)
        ys = np.concatenate([y[:1], y[op.o_h:op.o_p][ids], y[op.o_p:op.o_u][to], y[op.o_u:]])
        res = FL.solve(o2, tol=tol, max_iter=min(it + step, max_iter), y0=ys, mu0=take(mu, pick), omega0=om, omega_min=omega_min, it0=it, log=log, log_every=log_every)
        it, om = res.iterations, res.omega
        y[0], y[op.o_u:] = res.y[0], res.y[o2.o_u:]
        y[op.o_h + ids], y[op.o_p + to] = res.y[o2.o_h:o2.o_p], res.y[o2.o_p:o2.o_u]
        put(mu, pick, res.mu)
        inside = o2.viol(res.y)
        o2.m.fill_(1)
        nbs = o2.chi2() ** 0.5
        o2 = None                                                            # its rows leave the card before the pieces come
        torch.cuda.empty_cache()
        whole = op.viol(y)
        kkt = max(res.kkt, whole[0] ** 0.5 / (1 + nbs))
        log(f'  rows: after {it} iterations {"" if res.converged else "not "}converged; worst violation {inside[1]:.2e} inside, {whole[1]:.2e} on all rows; norm {inside[0] ** 0.5:.2e}, {whole[0] ** 0.5:.2e}  {time.time() - t0:.0f}s')
        more = whole[1] > max(1.0001 * inside[1], 1e-7)
        if whole[0] <= 4 * inside[0]:                                        # longer stretches once the choice of rows has settled
            step *= 2
        if more and it >= max_iter and extra < 4 and not res.timed_out:
            extra, max_iter = extra + 1, it + max(1000, max_iter // 20)
        end = res.timed_out or it >= max_iter
        if (res.converged and not more) or end:
            break
        if checkpoint is not None and time.time() - t_ck >= checkpoint_every:
            checkpoint(y, mu, dict(iterations=it, omega=om, kkt=kkt, primal=float(y[0]), dual=res.dual_obj))
            t_ck = time.time()
        if more:
            pick, th = choose(op, y, theta / 2, old_rows(pick, int(np.count_nonzero(pick))), room, cap)
    out = FL.Result()
    out.y, out.mu, out.iterations, out.omega, out.kkt, out.primal_obj, out.dual_obj, out.restarts, out.converged, out.timed_out = y, mu, it, om, kkt, float(y[0]), res.dual_obj, res.restarts, res.converged, res.timed_out
    return out
