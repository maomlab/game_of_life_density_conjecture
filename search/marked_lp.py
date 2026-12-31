"""The strip LP of every period with a third generation (ROADMAP P, 2026-12-27): marks d = 1 where z = F(F(x)) differs from x.

The graph is csrc/marked_orbits.c.  For every row (vertex v = (a, b, k, q), letter c of the next column, marks mp, own, mq of column b)

    h(next) - h(v) + phi(k, top letter) + phi(q, bottom letter, upside down) + G(block) + psi(x on 3 x w) - psi(y on 3 x w)  <=  0,
    G = chi(b) - eta + f(block) + Theta(x, y on the block) - Theta(y, z on the block),      block = x, y, z on columns a', a, b.

phi is a function of a state and a letter with its two marks and odd under the flip (it telescopes from strip to strip because a row pair has the same marks in both strips that contain it);
f sums to 0 over the eight images of every block (x, y, z); Theta is a function of the pair blocks, one value per class (what else a Theta could do, f can do): summed over the generations of
an oscillator Theta(X_t, X_t+1) - Theta(X_t+1, X_t+2) cancels; psi is the tie of two generations on wider blocks (TIME_WIDTH=w, the states must know w - 1 letters).
So eta >= the value proves density <= 1/2 + eta / 2 for every oscillator whose windows lie in the set.

DEFECT=1: the price of a defect.  The unknown lambda: chi - lambda * (own mark) in place of chi, objective lambda + BIGM * eta with eta >= 0 replaced by the free eta of the LP (not built yet).

usage: marked_lp.py GRAPH SAVE.npz        env TOL, MAXIT, LIMIT (seconds), CKPT=file.npz, SEA_CERT= SEA_TABLE=, TIME_WIDTH, WARM=point.npz WARM_GRAPH=prefix [WARM_SEA=table.npz], LOG_EVERY, OMEGA0, OMEGA_MIN, FIX_ETA=v (a point that satisfies every row at eta = v)"""
import ctypes
import os
import sys
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'src'), os.path.join(ROOT, 'search')]
import marked_graph as MG            # noqa: E402
import strip_fast_lp as FL           # noqa: E402

T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731


class Rows(ctypes.Structure):
    _fields_ = FL.Rows._fields_ + [('own', ctypes.c_void_p), ('pre', ctypes.c_void_p), ('ng', ctypes.c_int64), ('pair', ctypes.c_int64), ('pl', ctypes.c_void_p),
                                    ('abits', ctypes.c_void_p), ('aat', ctypes.c_void_p)]


class Blocks(ctypes.Structure):
    _fields_ = [('n', ctypes.c_int64), ('nu', ctypes.c_int64)] + [(x, ctypes.c_void_p) for x in ('gi', 'q', 'i', 'l', 'chi', 'cls', 'wt')]


def library(name='marked_rows'):
    so = os.path.join(ROOT, 'bin', f'lib{name}.so')
    L = ctypes.CDLL(so)
    assert os.path.getmtime(so) >= os.path.getmtime(os.path.join(ROOT, 'csrc', name + '.cu')), 'hpc/tools/build_cuda.sh ' + name
    vp, i64, dbl = ctypes.c_void_p, ctypes.c_int64, ctypes.c_double
    L.rows_sweep.argtypes = [ctypes.c_int, ctypes.POINTER(Rows), ctypes.POINTER(FL.Step)] + [vp] * 10
    L.phi_expand.argtypes = L.phi_contract.argtypes = [i64, vp, vp, vp]
    L.cols_box.argtypes = [i64, vp, vp]
    if name == 'marked_rows_compact':
        L.pack_bits.argtypes, L.pack_take.argtypes = [i64, vp, ctypes.c_float, vp, vp], [i64] + [vp] * 4
        L.blocks_expand.argtypes, L.blocks_contract.argtypes = [ctypes.POINTER(Blocks), dbl, dbl, vp, vp, vp], [ctypes.POINTER(Blocks), vp, vp, vp]
        L.places_expand.argtypes = L.places_contract.argtypes = [i64, vp, vp, vp, vp, ctypes.c_int]
    L.cols_bar.argtypes = [i64, dbl, dbl, vp, vp, vp, vp, ctypes.c_int] + ([vp] if name == 'marked_rows_compact' else [])
    L.cols_step.argtypes = [i64, dbl, dbl, dbl, dbl, dbl] + [vp] * 6
    L.cols_restart.argtypes = [i64, dbl, dbl] + [vp] * 6
    return L


# ---- blocks (x, y, z) on 3 x 3 cells: code = letters of a', a, b (18 bits) << 9 | marks of a', a, b (rows -1, 0, 1: bits 0-2 of each)
def planes(code):
    """x, y and the marks as 9-bit numbers, bit r + 3 i for row r of column i"""
    a, b, c, m = (code >> 21) & 63, (code >> 15) & 63, (code >> 9) & 63, code & 511
    return (a & 7) | (b & 7) << 3 | (c & 7) << 6, (a >> 3) | (b >> 3) << 3 | (c >> 3) << 6, (m >> 6) | ((m >> 3) & 7) << 3 | (m & 7) << 6


def join(x, y, m):
    lo = lambda q, i: (q >> (3 * i)) & 7   # noqa: E731
    return ((lo(x, 0) | lo(y, 0) << 3) << 21) | ((lo(x, 1) | lo(y, 1) << 3) << 15) | ((lo(x, 2) | lo(y, 2) << 3) << 9) | lo(m, 0) << 6 | lo(m, 1) << 3 | lo(m, 2)


def _moves():
    """the eight symmetries on 9-bit planes; number 1 is the vertical flip (row r -> 2 - r)"""
    out = []
    for f in (lambda i, r: (i, r), lambda i, r: (i, 2 - r), lambda i, r: (2 - i, r), lambda i, r: (2 - i, 2 - r),
              lambda i, r: (r, i), lambda i, r: (r, 2 - i), lambda i, r: (2 - r, i), lambda i, r: (2 - r, 2 - i)):
        q, t = np.arange(512), np.zeros(512, dtype=np.int64)
        for i in range(3):
            for r in range(3):
                i2, r2 = f(i, r)
                t |= ((q >> (r + 3 * i)) & 1) << (r2 + 3 * i2)
        out.append(t)
    return out


MOVES = _moves()


def image_tables():
    """a symmetry moves the 27 bits of a block, so the image is that of its low 14 bits | that of its high 13"""
    out = []
    for q in (np.arange(1 << 14), np.arange(1 << 13) << 14):
        x, y, m = planes(q)
        out.append([join(t[x], t[y], t[m]) for t in MOVES])
    return out


IMAGES = image_tables()


def images(code):
    code = np.asarray(code, dtype=np.int64)
    lo, hi, out = code & 0x3FFF, code >> 14, np.empty((8,) + code.shape, dtype=np.int64)
    for a, b, o in zip(*IMAGES, out):
        np.take(a, lo, out=o, mode='clip')                   # clip: no copy; no number is out of range
        o |= b[hi]
    return out


PAIRS = np.minimum.reduce([t[np.arange(1 << 18) & 511] | t[np.arange(1 << 18) >> 9] << 9 for t in MOVES])


def pair_class(x, y):
    """the class of the pair block (x, y) under the eight symmetries: its smallest image"""
    return PAIRS[x | y << 9]


def number(a, size):
    """np.unique(a, return_inverse=True) for numbers under `size`, by a table instead of sorting when there are many"""
    if len(a) < size >> 6:
        return np.unique(a, return_inverse=True)
    seen = np.zeros(size, dtype=bool)
    seen[a] = True
    val = np.flatnonzero(seen)
    at = np.empty(size, dtype=np.int64)
    at[val] = np.arange(len(val))
    return val, at[a]


def phi_space(tab):
    """phi is odd under the flip, the only symmetry here (marks do not have the exchange of the generations): per (state, letter) the smaller of the two images, the sign, and where phi is 0"""
    m = MG.flip_map(tab)
    m = np.where(m >= 0, m, np.arange(len(tab)))
    j = np.arange(64 * len(tab))
    v = m[j >> 6] * 64 + MG.FLIP64[j & 63]
    return np.minimum(j, v), np.where(v < j, -1, 1), v == j


def anchor_share():
    """ANCHOR: for which share of the rows there is room for a multiplier at the anchor of the iteration (COMPACT=1)"""
    return float(os.environ.get('ANCHOR', '0.15'))


class MarkedOp(FL.FastOp):
    def __init__(self, ed, T, dev='cuda:0', tw=0, verbose=True, whole=False, sparse=False, double=False):
        """whole: every image of a block that a row reads gets its column of f, read or not (for LPs on a part of the rows)
        sparse: phi on the card only at the places (state, letter) that the rows read (with COMPACT=1); self.pi, ps, code and gP then have an entry for each of these and a last one that is 0
        double: the layout in double precision whatever COMPACT says (for what works on exact numbers with these arrays)"""
        import torch
        import strip_sym as SY
        from gol_density import strips as S
        self.compact = os.environ.get('COMPACT', '0') == '1' and tw < 0 and not double      # 40 bytes a vertex for the iteration, not 72, 11 a row, not 14 (ROADMAP 4f)
        self.torch, self.dev, self.dev0, self.lib, self.dtype = torch, dev, dev, library('marked_rows_compact' if self.compact else 'marked_rows'), torch.float64
        tab, deg, blk = T['tab'], ed['deg'].astype(np.int64), ed['blk'].astype(np.int64)
        K, nl = tab.shape
        assert nl == 64 and (deg > 0).all()
        self.K, self.nl, self.nh, self.N = K, nl, len(ed['key']), len(ed['c'])
        self.ed = ed
        TOP, BOT = S._topbot()
        t_ = lambda x, dt: torch.as_tensor(np.asarray(x), device=dev).to(dt)   # noqa: E731
        first = np.concatenate([[0], np.cumsum(deg)[:-1]])
        self.first = np.concatenate([first, [self.N]])
        self.key = torch.as_tensor(ed['key'].view(np.int64), device=dev)
        self.cc = torch.as_tensor(ed['c'], device=dev)
        self.dst = torch.as_tensor(ed['dst'], device=dev)
        self.dst[t_(first, torch.int64)] |= -(1 << 31)
        self.vt = t_(np.searchsorted(first, np.arange(0, self.N, FL.TILE, dtype=np.int64)) - 1, torch.int32)
        self.top, self.tb = t_(TOP, torch.uint8), t_([SY.flip_pair(int(g)) for g in BOT], torch.uint8)
        self.prefix, pre = number(blk & 0x3FFFFFFF, 1 << 24)
        if whole:
            old, self.prefix = self.prefix, np.unique(images((self.prefix[:, None] << 3 | np.arange(8)).ravel()) >> 3)
            pre = np.searchsorted(self.prefix, old)[pre]
        self.pre = torch.as_tensor((pre.astype(np.uint32) | (blk >> 30 << 30).astype(np.uint32)).view(np.int32), device=dev)
        self.silent = 0                                       # rows that read nothing: bit 6 of the byte with bit 30 of blk, bit 7 with bit 31
        step = t_((blk >> 30) != 0, torch.bool)               # most vertices have none
        for i in range(0, self.N, 1 << 27):                  # the source of a row by a running sum over the marks of the first rows
            f = self.dst[i:i + (1 << 27)] < 0
            v = torch.cumsum(f, 0, dtype=torch.int32) + (int(self.vt[i // FL.TILE]) if i else -1)
            k = step[v].nonzero().ravel()
            self.silent += int(((self.pre[v[k]] >> 30 & 3) & (self.cc[i + k] >> 6).int() > 0).sum())
        del step, f, v, k
        self.ng = 8 * len(self.prefix)
        w = np.arange(1 << 18)
        x, y = [(w >> 12) >> s & 7 | ((w >> 6) >> s & 7) << 3 | (w >> s & 7) << 6 for s in (0, 3)]
        n = np.array([bin(i).count('1') for i in range(512)])[y & ~16]
        self.own = t_(((n == 3) | ((y >> 4 & 1 == 1) & (n == 2))) ^ (x >> 4 & 1 == 1), torch.uint8)
        self.row_arrays(False)
        p = lambda t: ctypes.c_void_p(t.data_ptr())   # noqa: E731
        self.rows = Rows(self.nh, self.N, *[p(t) for t in (self.key, self.cc, self.dst, self.vt, self.top, self.tb, self.m, self.ma, self.s)], None, p(self.own), p(self.pre), self.ng, int(tw < 0), None, *([p(self.abits), p(self.aat)] if self.compact else []))
        self.gP = torch.zeros(K * nl, dtype=torch.float64, device=dev)
        self.tw, self.bounds, tail = tw, False, 0
        if tw:
            tail = (FourTies.SIZE if tw < 0 else 8 * 8 ** (tw - 1)) + 8
        self.gG = torch.zeros(self.ng + tail, dtype=torch.float64, device=dev)
        # a sweep with multiplier 1: which blocks and which (state, letter) pairs the rows read
        self.m.fill_(1)
        gh = torch.zeros(self.nh, dtype=self.real, device=dev)
        self.sweep(FL.ATMU, None, None, None, gh)
        used, seen = (self.gP > 0).cpu().numpy(), np.flatnonzero((self.gG[:self.ng] > 0).cpu().numpy())
        assert float(self.gG[:self.ng].sum()) == self.N - self.silent
        self.place = None
        if sparse and self.compact:
            got = used.reshape(K, nl)
            before = np.cumsum(got.sum(axis=1), dtype=np.int64)
            pl = np.stack([np.packbits(got, axis=1, bitorder='little').view(np.int64).ravel(), before - got.sum(axis=1)], axis=1)
            self.place = torch.as_tensor(pl, device=dev)
            self.rows.pl = self.place.data_ptr()
            self.gP = None
            self.gP = torch.zeros(int(before[-1]) + 1, dtype=torch.float64, device=dev)
            del got, before, pl
        if tw < 0:                                           # once more with random multipliers: which places of the ties are read (they come with both signs, so 1 could cancel)
            self.hist = torch.as_tensor(FourTies.history(self.prefix.astype(np.int64) if self.compact else blk).view(np.int64), device=dev)         # before the sweep: here d.pre is the number of a block, not the block; compact: one a block
            self.rows.hist = self.hist.data_ptr()
            self.m.uniform_(0.5, 1.5, generator=torch.Generator(dev).manual_seed(1))
            self.sweep(FL.ATMU, None, None, None, gh)
            read = (self.gG[self.ng:-8] != 0).cpu().numpy()
        self.m.zero_()
        del gh
        self.codes = code = self.prefix[seen >> 3] << 3 | (seen & 7)
        if whole:
            self.codes = code = np.unique(images(code))
            seen = np.searchsorted(self.prefix, code >> 3) << 3 | (code & 7)
        self.nw = len(code)
        self.gi = t_(seen, torch.int32)
        if not self.compact:
            self.gw = torch.arange(self.nw, dtype=torch.int32, device=dev)
        x, y, _ = planes(code)
        self.chi = t_(((x >> 7) & 1) + ((y >> 7) & 1) - 1.0, self.real)       # column b is column 2 of the block, its middle row bit 7
        nu, entries, self.missing = self.block_space(code)
        self.nu = nu
        if self.compact:
            q, i, l, cls, wt = entries
            self.bq, self.bi, self.bl, self.cls, self.wt, self.ncls = *(t_(v, torch.int32) for v in (q, i, l, cls)), t_(wt, torch.int8), int(cls.max()) + 1 if len(cls) else 1
            self.blocks = Blocks(self.nw, self.o_theta, *[p(v) for v in (self.gi, self.bq, self.bi, self.bl, self.chi, self.cls, self.wt)])
        else:
            pr, pc, pv = entries
            assert (pv * 8 == np.rint(pv * 8)).all()         # so 32 bits hold them exactly: 12 bytes an entry instead of 24, 8 entries a block
            self.pr, self.pc, self.pv = t_(pr, torch.int32), t_(pc, torch.int32), t_(pv, torch.float32)
        del entries
        # phi, as in FastOp
        prep, psgn, pzero = phi_space(tab)
        use = used & ~pzero
        reps = np.unique(prep[use])
        pi = np.zeros(K * nl, dtype=np.int64)
        pi[use] = np.searchsorted(reps, prep[use])
        self.np_ = len(reps)
        there = lambda x: x if self.place is None else np.append(x[used], x.dtype.type(0))      # noqa: E731
        if not self.compact:                                 # else self.code says it
            self.pi, self.ps = t_(there(pi), torch.int32), t_(there(np.where(use, psgn, 0)), torch.int8)
        self.full = (reps, prep, psgn, pzero)
        cd = np.where(use, psgn.astype(np.int64) * (pi + 1), 0)
        o = np.flatnonzero(use)
        o = o[np.argsort(pi[o], kind='stable')]
        cnt = np.bincount(pi[o], minlength=self.np_)
        mem = np.zeros((self.np_, 4), dtype=np.int32)
        mem[pi[o], np.arange(len(o)) - np.repeat(np.cumsum(cnt) - cnt, cnt)] = psgn[o] * (o + 1 if self.place is None else np.cumsum(used, dtype=np.int64)[o])
        self.code, self.mem = t_(there(cd), torch.int32), t_(mem.ravel(), torch.int32)
        self.o_h, self.o_p = 1, 1 + self.nh
        self.o_u = self.o_p + self.np_
        self.o_r = self.o_m = self.nv = self.o_u + nu
        self.nr = self.nm = 0
        self.nt, self.o_t = 0, self.nv
        if tw:
            if tw < 0:
                at, sg, self.tid = FourTies.columns(tw)
                pos = np.flatnonzero((sg != 0) & read)       # an iteration touches these only, not all 2^21 + 2^24 places
                if self.compact:
                    assert self.ng + tail < 1 << 31
                    self.tpos, self.tcode = t_(pos + self.ng, torch.int32), t_(sg[pos] * (at[pos].astype(np.int64) + 1), torch.int32)
                else:
                    at, self.tpos, self.tsg = at[pos], t_(pos + self.ng, torch.int64), t_(sg[pos], torch.int8)
            else:
                hist, at, self.tid = wide_columns(T, ed['key'], tw)
                self.hist = torch.as_tensor(hist.view(np.int64), device=dev)
                self.rows.hist = self.hist.data_ptr()
            self.nt, self.ntheta = len(self.tid) if tw < 0 else int(at.max()) + 1, len(self.tid)
            if not self.compact:
                self.tat = t_(at, torch.int64)
            self.nv += self.nt
        self.dc = torch.ones(self.nv, dtype=torch.float32, device=dev)
        self.g = torch.zeros(self.nv, dtype=self.real, device=dev)
        if verbose:
            say(f'LP: {self.N} rows ({self.silent} silent), {self.nv} columns (h {self.nh}, phi {self.np_} at {len(self.gP)} of {K * nl} places, blocks {self.nw} -> u + Theta {nu}, wide tie {self.nt}); {self.missing.sum()} blocks have an image that no row reads')

    def row_arrays(self, parked):
        t = self.torch
        self.m = t.zeros(self.N, dtype=t.float32, device=self.dev)
        if self.compact:                                     # the anchor of the multipliers: anchor()
            nt = (self.N + FL.TILE - 1) // FL.TILE
            self.ma, self.abits, self.aat = t.zeros(max(1024, int(anchor_share() * self.N)), dtype=t.float32, device=self.dev), t.zeros(8 * nt, dtype=t.int32, device=self.dev), t.zeros(nt, dtype=t.int32, device=self.dev)
            self.most = 0.0                                  # the largest share of rows with a multiplier at an anchor
        else:
            self.ma = t.zeros(self.N, dtype=t.float32, device=self.dev)
        self.s = t.full((self.N,), 128, dtype=t.uint8, device=self.dev)      # the scaling 2^((128 - s) / 8)

    def scale_to_m(self):
        for i in range(0, self.N, 1 << 27):
            self.m[i:i + (1 << 27)] = self.torch.exp2(0.125 * (128 - self.s[i:i + (1 << 27)].float()))

    # ---- the compact layout: what FastOp does with entries and int64 indices
    def anchor(self):
        """The multipliers of now are the anchor.  Room is for anchor_share() of the rows: with more, the smallest become 0, here and in the iterate, and the answer is True: then A^T m has to be made anew."""
        t, cut = self.torch, 0.0
        for i in range(100):
            assert self.lib.pack_bits(self.N, self.ptr(self.m), cut, self.ptr(self.abits), self.ptr(self.aat)) == 0
            n = int(self.aat.sum(dtype=t.int64))
            self.most = max(self.most, n / self.N)
            if n <= len(self.ma):
                break
            if cut:
                cut *= 1.1
            else:
                x = self.m[::max(1, self.N >> 22)]
                x = x[x > 0]
                cut = float(x.kthvalue(min(len(x), max(1, int((1 - 0.97 * len(self.ma) / n) * len(x)))))[0]) if len(x) else 1e-12
        else:
            raise RuntimeError('anchor')
        self.aat.copy_(self.aat.cumsum(0, dtype=t.int64) - self.aat)
        assert self.lib.pack_take(self.N, *map(self.ptr, (self.abits, self.aat, self.m, self.ma))) == 0
        return cut > 0

    def split(self, y0):
        """the scaled columns of an unscaled point as (what single precision leaves out, single precision)"""
        t = self.torch
        yd, ya = (t.empty(self.nv, dtype=t.float32, device=self.dev) for _ in range(2))
        for a in range(0, self.nv, 1 << 25):
            x = t.as_tensor(y0[a:a + (1 << 25)], device=self.dev).double() / self.dc[a:a + (1 << 25)]
            ya[a:a + (1 << 25)] = x.float()
            yd[a:a + (1 << 25)] = (x - x.float().double()).float()
        return yd, ya

    def expand(self, x, const=1.0, absval=False, inf=False):
        if not self.compact:
            return super().expand(x, const, absval, inf)
        t = self.torch
        x = x.to(self.real)
        P, G = t.zeros(len(self.gP), dtype=self.real, device=self.dev), t.zeros(len(self.gG), dtype=self.real, device=self.dev)
        if self.np_:
            assert self.lib.phi_expand(len(P), self.ptr(self.code), self.ptr(x[self.o_p:self.o_u]), self.ptr(P)) == 0
        if absval:                                           # x > 0 here
            assert const == 0
            P.abs_()
            self.blocks_abs(x, G, inf)
        else:
            M = t.zeros(self.ncls, dtype=t.float64, device=self.dev)
            assert self.lib.blocks_expand(ctypes.byref(self.blocks), float(x[0]), const, self.ptr(x[self.o_u:]), self.ptr(M), self.ptr(G)) == 0
        if self.nt:
            assert self.lib.places_expand(len(self.tpos), *map(self.ptr, (self.tpos, self.tcode, x[self.o_t:], G)), int(absval)) == 0
        return x[self.o_h:self.o_p], P, G

    def contract(self, g):
        if not self.compact:
            return super().contract(g)
        t = self.torch
        g[0] = -self.gG[:self.ng].sum()                      # every row that reads a block reads one of self.gi
        g[self.o_p:] = 0
        if self.np_:
            assert self.lib.phi_contract(self.np_, self.ptr(self.mem), self.ptr(self.gP), self.ptr(g[self.o_p:self.o_u])) == 0
        M = t.zeros(self.ncls, dtype=t.float64, device=self.dev)
        assert self.lib.blocks_contract(ctypes.byref(self.blocks), *map(self.ptr, (self.gG, M, g[self.o_u:]))) == 0
        if self.nt:
            assert self.lib.places_contract(len(self.tpos), *map(self.ptr, (self.tpos, self.tcode, self.gG, g[self.o_t:])), 0) == 0

    def window_sums(self):
        return self.gG[self.gi] if self.compact else super().window_sums()

    def window_terms(self, y):
        assert not self.compact
        return super().window_terms(y)

    def parts(self, step=1 << 24):
        """the blocks by pieces: with a coset, with two numbers of Theta"""
        for a in range(0, self.nw, step):
            q, i = self.bq[a:a + step], self.bi[a:a + step]
            yield a, (q >= 0).nonzero().ravel(), (i >= 0).nonzero().ravel()

    def blocks_abs(self, x, G, inf):
        """the sums (inf: the largest) of |entry| x over the entries of a block, eta's 1 too.  A coset is at most half of its class, so its own entry 1 - w is at least w"""
        t, u, w = self.torch, x[self.o_u:].double(), self.wt.double() / 8
        assert not len(w) or float(w.max()) <= 0.5
        M = t.zeros(self.ncls, dtype=t.float64, device=self.dev)
        z = w * u[:len(w)]
        M.scatter_reduce_(0, self.cls.long(), z, reduce='amax') if inf else M.index_add_(0, self.cls, z)
        for a, k, j in self.parts():
            f = x[0].double().expand(min(1 << 24, self.nw - a)).clone()
            q = self.bq[a + k]
            own = (1 - w[q] if inf else 1 - 2 * w[q]) * u[q]
            f[k] = t.maximum(f[k], t.maximum(M[self.cls[q]], own)) if inf else f[k] + M[self.cls[q]] + own
            for b in (self.bi, self.bl):
                v = u[self.o_theta + b[a + j]]
                f[j] = t.maximum(f[j], v) if inf else f[j] + v
            G[self.gi[a:a + (1 << 24)]] = f.float()

    def columns_abs(self, g, inf):
        """the other way: from the numbers of the last sweep (STATINF, STATONE) to all columns but h, |entry| in place of the entry"""
        t, how = self.torch, 'amax' if inf else 'sum'
        g[0] = self.gG[:self.ng].max() if inf else self.gG[:self.ng].sum()
        for a in range(0, len(self.code), 1 << 24):
            c = self.code[a:a + (1 << 24)]
            k = c.nonzero().ravel()
            g[self.o_p:self.o_u].scatter_reduce_(0, c[k].abs().long() - 1, self.gP[a + k].to(g.dtype), reduce=how)
        M, u, w = t.zeros(self.ncls, dtype=t.float64, device=self.dev), t.zeros(self.o_t - self.o_u, dtype=t.float64, device=self.dev), self.wt.double() / 8
        for a, k, j in self.parts():
            f = self.gG[self.gi[a:a + (1 << 24)]]
            q = self.bq[a + k].long()
            u.scatter_reduce_(0, q, f[k], reduce=how)
            M.scatter_reduce_(0, self.cls[q].long(), f[k], reduce=how)
            for b in (self.bi, self.bl):
                u.scatter_reduce_(0, self.o_theta + b[a + j].long(), f[j], reduce=how)
        n = len(w)
        u[:n] = t.maximum((1 - w) * u[:n], w * M[self.cls]) if inf else (1 - 2 * w) * u[:n] + w * M[self.cls]
        g[self.o_u:self.o_t] = u.to(g.dtype)
        if self.nt:
            assert self.lib.places_contract(len(self.tpos), *map(self.ptr, (self.tpos, self.tcode, self.gG, g[self.o_t:])), 2 if inf else 1) == 0

    def precondition(self, ruiz=10):
        if not self.compact:
            return super().precondition(ruiz)
        t = self.torch
        for i in range(ruiz + 1):
            inf = i < ruiz
            h, P, G = self.expand(self.dc, 0.0, True, inf)
            g = t.zeros(self.nv, dtype=self.real, device=self.dev)
            self.sweep(FL.STATINF if inf else FL.STATONE, h, P, G, g[self.o_h:self.o_p])
            del h, P, G
            self.columns_abs(g, inf)
            g.mul_(self.dc)
            self.dc /= t.where(g > 0, g, 1.0).sqrt_()

    def block_space(self, code):
        """f + Theta - Theta as a matrix on free variables: u on the pairs {block, its flip}, f = u - the mean of u over the class; Theta on the classes of pair blocks."""
        im = images(code)
        cos, cls = np.minimum(im[0], im[1]), im.min(axis=0)
        qs, q = number(cos, 1 << 27)
        cs, cq = np.unique(images(qs).min(axis=0), return_inverse=True)                  # class of every coset
        size_q = 1 + (images(qs)[1] != qs)
        iq = np.sort(images(cs), axis=0)
        size_c = 1 + (iq[1:] != iq[:-1]).sum(axis=0)                                        # blocks in the whole class, read by rows or not
        have = np.bincount(cq, size_q, len(cs))
        ci = np.searchsorted(cs, cls)
        missing = have[ci] < size_c[ci]
        nq = np.bincount(cq, minlength=len(cs))
        o = np.argsort(cq, kind='stable')
        st = np.concatenate([[0], np.cumsum(nq)])
        keep = size_c[cq] > size_q                                                          # a class that is one coset has f = 0
        col = np.where(keep, np.cumsum(keep) - 1, -1)
        nu = int(keep.sum())
        if self.compact:                                     # three numbers a block (its coset and two classes of pair blocks), two a coset (its class and its share of it, in eighths)
            x, y, m = planes(code)
            A, B = pair_class(x, y), pair_class(y, x ^ m)
            self.pairs, ab = number(np.concatenate([A, B]), 1 << 18)
            i, l = ab[:len(code)], ab[len(code):]
            self.nth, self.cosets, self.o_theta = len(self.pairs), qs[keep], nu
            share = 8 * size_q[keep] // size_c[cq[keep]]
            assert (share * size_c[cq[keep]] == 8 * size_q[keep]).all()
            return nu + self.nth, (col[q], np.where(i != l, i, -1), np.where(i != l, l, -1), np.unique(cq[keep], return_inverse=True)[1], share), missing
        # rows: every block of a class with more than one coset reads all cosets of its class
        n = np.where(keep[q], nq[ci], 0)
        r = np.repeat(np.arange(len(code)), n)
        k = np.arange(len(r)) - np.repeat(np.cumsum(n) - n, n)
        j = o[st[ci[r]] + k]
        v = (j == q[r]).astype(np.float64) - size_q[j] / size_c[ci[r]]
        x, y, m = planes(code)
        A, B = pair_class(x, y), pair_class(y, x ^ m)
        self.pairs, ab = number(np.concatenate([A, B]), 1 << 18)
        i, l = ab[:len(code)], ab[len(code):]
        d = np.flatnonzero(i != l)
        self.nth = len(self.pairs)
        self.cosets, self.o_theta = qs[keep], nu
        return nu + self.nth, (np.concatenate([r, d, d]), np.concatenate([col[j], nu + i[d], nu + l[d]]), np.concatenate([v, np.ones(len(d)), -np.ones(len(d))])), missing

    def save(self, path, res, T, **more):
        reps, prep, psgn, pzero = self.full
        at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
        phi = np.where((reps[at] == prep) & ~pzero, psgn * res.y[self.o_p:self.o_u][at], 0).reshape(-1, 64)
        tmp = path + '.tmp.npz'
        np.savez(tmp, eta=res.primal_obj, dual=res.dual_obj, kkt=res.kkt, omega=res.omega, iterations=res.iterations, h=res.y[self.o_h:self.o_p], key=self.ed['key'], phi=phi.astype(np.float64),
                 u=res.y[self.o_u:self.o_u + self.o_theta], cosets=self.cosets, theta=res.y[self.o_u + self.o_theta:self.o_t], pairs=self.pairs, mu=res.mu,
                 **(dict(wide=res.y[self.o_t:], wide_id=self.tid, wide_n=self.tw) if self.nt else {}), **more)
        os.replace(tmp, path)


class FourTies:
    """TIME_WIDTH=-4: the tie Psi(x on a', a, b, c; y on a', a, b) - Psi(y on a', a, b, c; z on a', a, b), what a row knows of (x, y) and of (y, z) on 3 x 4 cells; sound as Theta is.  TIME_WIDTH=-5: with it a
    function of (x, y) on a', a, b, c that is odd under the mirror image (left and right): the sum over a strip and its mirror image is 0.  -6: only that.  No rows, only columns (2026-12-29).
    Numbers of Psi, three bits each from the lowest: x on c, b, a, a', y on a, a', b; those of the other from 2^21 on: x on c, y on c, x on b, a, a', y on a, a', b."""
    SIZE = (1 << 21) + (1 << 24)
    kept = {}

    @staticmethod
    def history(blk):
        v = lambda i: blk >> i & 7                           # noqa: E731
        xp, xa, xb, yp, ya, yb, zp, za = v(18), v(12), v(6), v(21), v(15), v(9), v(18) ^ v(3), v(12) ^ v(0)
        hi, lo = xb | xa << 3 | xp << 6 | ya << 9 | yp << 12 | yb << 15, yb | ya << 3 | yp << 6 | za << 9 | zp << 12
        return hi.astype(np.uint64) << np.uint64(32) | lo.astype(np.uint64)

    @classmethod
    def columns(cls, tw):
        """for every number its column and sign, and the numbers of the columns"""
        if tw in cls.kept:
            return cls.kept[tw]
        f3 = np.array([(q & 1) << 2 | q & 2 | q >> 2 for q in range(8)])
        flip = lambda c, n: sum(f3[c >> i & 7] << i for i in range(0, 3 * n, 3))     # noqa: E731
        at, sg, ids = np.zeros(cls.SIZE, dtype=np.int64), np.zeros(cls.SIZE, dtype=np.int8), []
        if tw != -6:
            c = np.arange(1 << 21)
            i, at[:1 << 21] = np.unique(np.minimum(c, flip(c, 7)), return_inverse=True)
            sg[:1 << 21] = 1
            ids.append(i)
        if tw != -4:
            wl, c = MG.window_bits('all').astype(bool), np.arange(1 << 24)
            xc, yc, xb, xa, xp, ya, yp, yb = (c >> i & 7 for i in range(0, 24, 3))
            join = lambda p, a, b, c: c[0] | c[1] << 3 | b[0] << 6 | a[0] << 9 | p[0] << 12 | a[1] << 15 | p[1] << 18 | b[1] << 21     # noqa: E731
            P, A, B, C = (xp, yp), (xa, ya), (xb, yb), (xc, yc)
            assert (join(P, A, B, C) == c).all()
            w = lambda l, m, r: wl[(l[0] | l[1] << 3) << 12 | (m[0] | m[1] << 3) << 6 | r[0] | r[1] << 3]     # noqa: E731
            mir = join(C, B, A, P)
            lo, hi = np.minimum(c, flip(c, 8)), np.minimum(mir, flip(mir, 8))
            k = np.flatnonzero(w(P, A, B) & w(A, B, C) & (lo != hi))
            i, j = np.unique(np.minimum(lo, hi)[k], return_inverse=True)
            at[(1 << 21) + k], sg[(1 << 21) + k] = j + sum(map(len, ids)), np.where(lo[k] < hi[k], 1, -1)
            ids.append(i + (1 << 21))
        cls.kept[tw] = at, sg, np.concatenate(ids)
        return cls.kept[tw]

    @classmethod
    def entries(cls, tw, blk, by, own, silent):
        """what rows read, for arrays: blk (of the row's vertex), its byte, own (the mark of the middle cell of a, b, c): [(column, sign)], sign 0: nothing; the second one is taken away in the row"""
        at, sg, _ = cls.columns(tw)
        by, h = by.astype(np.int64), cls.history(blk.astype(np.int64))
        hx, hy, c, mb = (h >> np.uint64(32)).astype(np.int64), (h & np.uint64(0xFFFFFFFF)).astype(np.int64), by & 63, by >> 6 & 1 | own.astype(np.int64) << 1 | by >> 7 << 2
        p = [hx * 8 + (c & 7), hy * 8 + (c >> 3) + ((blk.astype(np.int64) >> 6 & 7 ^ mb) << 18), (1 << 21) + hx * 64 + c]
        off = [silent] * 3
        return [(at[q].astype(np.int32), np.where(o, 0, sg[q]).astype(np.int8)) for q, o in zip(p, off)]

    @classmethod
    def integers(cls, tw, num):
        """integers for the columns: the values at all places for csrc/marked_bf.c, and what search/marked_check.py reads: by cells, bit r + 3 i for row r of the column i"""
        at, sg, ids = cls.columns(tw)
        A = np.concatenate([np.asarray(num, dtype=np.int64), [0]])[np.where(sg, at, len(ids))] * sg
        c, v = np.arange(1 << 24), lambda i: c >> i & 7      # noqa: E731
        mir_at = v(12) | v(9) << 3 | v(6) << 6 | v(0) << 9 | (v(18) | v(15) << 3 | v(21) << 6 | v(3) << 9) << 12
        c = np.arange(1 << 21)
        psi_at = v(9) | v(6) << 3 | v(3) << 6 | v(0) << 9 | (v(15) | v(12) << 3 | v(18) << 6) << 12
        p, m = np.flatnonzero(A[:1 << 21]), np.flatnonzero(A[1 << 21:])
        return A, dict(psi_at=psi_at[p], psi=A[p], mir_at=mir_at[m], mir=A[(1 << 21) + m])


def wide_columns(T, key, w):
    """strip_time_words.columns for tables over 64 letters: x and y on the last w - 1 columns of every vertex."""
    import strip_time_words as TW
    tab, g = T['tab'], history(T, w - 1)
    key = key.astype(np.uint64)
    k, q = (((key >> np.uint64(s)) & np.uint64(0x1FFFFFF)).astype(np.int64) for s in (25, 0))
    out = []
    for s in (0, 2):
        c = 0
        for j in range(w - 1):                               # j = 0 the last letter
            a, b = (g[k] >> (4 * j + s)) & 3, (g[q] >> (4 * j + s)) & 3
            assert np.array_equal(a >> 1, b >> 1), 'the two row pairs disagree on the middle row'
            c = c | (a | (b & 1) << 2) << (3 * j)
        out.append(c)
    ab = (key >> np.uint64(50)).astype(np.int64)
    for t, h in enumerate(out):
        assert np.array_equal(h & 7, (ab >> (3 * t)) & 7) and np.array_equal((h >> 3) & 7, (ab >> (6 + 3 * t)) & 7), 'history and key disagree'
    code = np.arange(8 ** w)
    ids, at = np.unique(np.minimum(code, TW.flip(code, w)), return_inverse=True)
    return (out[0].astype(np.uint64) << np.uint64(32)) | out[1].astype(np.uint64), at.ravel(), ids


def history(T, n):
    """the last n letters without marks (4 bits each, the newest lowest) of every state, checked on every step; the start counts as dead cells"""
    tab = T['tab'].astype(np.int64)
    val, seen, todo = np.zeros(len(tab), dtype=np.int64), np.zeros(len(tab), dtype=bool), np.array([0])
    seen[0] = True
    g, full, sil = np.arange(64) & 15, (1 << (4 * n)) - 1, (T['last'] >> 20 & 1) == 1
    step = lambda v, s: np.where(s[:, None] & (np.arange(64) >= 16), v[:, None], ((v[:, None] << 4) | g) & full)      # silent steps read nothing
    while len(todo):
        t, v = tab[todo], step(val[todo], sil[todo])
        ok = t >= 0
        new, i = np.unique(t[ok], return_index=True)
        fresh = ~seen[new]
        val[new[fresh]] = v[ok][i[fresh]]
        seen[new] = True
        todo = new[fresh]
    ok = (tab >= 0) & seen[:, None]
    assert (val[np.maximum(tab, 0)] == step(val, sil))[ok].all(), f'the states do not know their last {n} letters'
    return val


def ptr(a):
    return a.ctypes.data_as(ctypes.c_void_p)


def old_vertices(old_key, key, old):
    """the vertex of the coarser graph under every vertex (-1: none), and whether it lies there upside down; old: the coarser state under every state (csrc/marked_carry.c)"""
    old_key, key, old = (np.ascontiguousarray(a, dtype=t) for a, t in ((old_key, np.uint64), (key, np.uint64), (old, np.int64)))
    f3 = np.array([((e & 1) << 2) | (e & 2) | (e >> 2) for e in range(8)])
    fl = np.array([f3[e & 7] | f3[e >> 3] << 3 for e in range(64)])
    at, up, n = np.empty(len(key), dtype=np.int64), np.empty(len(key), dtype=bool), ctypes.c_int64
    r = MG.shared('marked_carry').join(n(len(old_key)), ptr(old_key), n(len(key)), ptr(key), n(len(old)), ptr(old), ptr(at), ptr(up))
    assert r == 0, f'join: {r}'
    return at, up, fl


def state_map(T, old, sea):
    """the state of the table `old` under every state of T, both made by marked_sea.drop_table, if the sea's table of T refines that of `old` (sea: the coarser state under every state)"""

    def code(X, s):
        short, ones = np.zeros(len(X['tab']), dtype=np.int64), np.unique(X['tab'][0])      # words of one and two letters at the start look like others
        for q, n in ((X['tab'][ones[ones >= 0]], 2), (X['tab'][0], 1)):
            short[np.unique(q[q >= 0])] = n
        short[0] = 3
        return (((np.where(X['sea'] >= 0, s, -1) + 1).astype(np.int64) * 4 + X['kind']) * 16 + X['marks']) * 4096 * 4 + X['word'].astype(np.int64) * 4 + short
    a, b = code(T, np.asarray(sea)[np.maximum(T['sea'], 0)]), code(old, old['sea'])
    o = np.argsort(b)
    assert (np.diff(b[o]) > 0).all(), 'two states of the coarser table look alike'
    at = o[np.minimum(np.searchsorted(b[o], a), len(b) - 1)]
    assert (b[at] == a).all(), f'{int((b[at] != a).sum())} states have none under them'
    return at


def lift(op, T, point, graph, steps=8):
    """A solved point of a coarser table (T['old']) on this graph: the unknowns that every row had before, and the multipliers shared among the copies of a row (strip_implicit_lp.lift_mu)."""
    Z, od, ed = np.load(point), MG.load(graph), op.ed
    old = T['old'].astype(np.int64) if len(od['key']) != len(ed['key']) or not np.array_equal(od['key'], ed['key']) else np.arange(len(T['tab']))      # the same graph: go on
    im, up, fl = old_vertices(od['key'], ed['key'], old)
    if (im < 0).any():                                       # only where the finer table rejects more (search/strip_joint_table.py)
        say(f'  {int((im < 0).sum())} vertices over none of the coarser graph start at the smallest h')
    y = np.zeros(op.nv)
    y[0] = float(Z['eta'])
    y[op.o_h:op.o_p] = np.where(im >= 0, Z['h'][im], Z['h'].min())
    reps, _, _, _ = op.full
    y[op.o_p:op.o_u] = Z['phi'][old[reps >> 6], reps & 63]
    for o, mine, ids, val in ((op.o_u, op.cosets, Z['cosets'], Z['u']), (op.o_u + op.o_theta, op.pairs, Z['pairs'], Z['theta'])) + (((op.o_t, op.tid, Z['wide_id'], Z['wide']),) if op.nt and 'wide' in Z.files and (int(Z['wide_n']) == op.tw or max(int(Z['wide_n']), op.tw) < 0) else ()):
        at = np.minimum(np.searchsorted(ids, mine), len(ids) - 1)
        y[o:o + len(mine)] = np.where(ids[at] == mine, val[at], 0)
    first = np.concatenate([[0], np.cumsum(ed['deg'], dtype=np.int64)])
    e, m = lift_mu(ed['deg'], first, ed['c'], ed['dst'], im, up, fl, od, MG.multipliers(Z), steps)
    mu = np.zeros(len(ed['c']), dtype=np.float32)
    mu[e] = m
    return y, mu, float(Z['omega'])


def places(deg, first, c, v, byte):
    """the places of the rows (vertex, byte of the letter), -1: there is none (csrc/marked_carry.c)"""
    deg, first, c, v, byte = (np.ascontiguousarray(a, dtype=t) for a, t in ((deg, np.uint16), (first, np.int64), (c, np.uint8), (v, np.int64), (byte, np.uint8)))
    e = np.empty(len(v), dtype=np.int64)
    MG.shared('marked_carry').places(ptr(deg), ptr(first), ptr(c), ctypes.c_int64(len(v)), ptr(v), ptr(byte), ptr(e))
    return e


def lift_mu(deg, first, c, dst, im, up, fl, od, mu, steps=8):
    """Multipliers of a coarser graph `od` on a finer one: (rows, multipliers).  P(v, row) = the share of the old row in the outflow of the old vertex; pi = the old outflow shared among the
    copies of the vertex and moved along P.  Only rows with a multiplier are touched.  im, up, fl: old_vertices."""
    r, m = mu if isinstance(mu, tuple) else MG.multipliers(dict(mu=mu))
    osrc = np.searchsorted(np.cumsum(od['deg'], dtype=np.int64), r, side='right')
    m, byte, nold = m.astype(np.float64), MG.pick(od['c'], r), len(od['deg'])
    out = np.bincount(osrc, m, nold)
    known = np.flatnonzero((im >= 0) & (out[im] > 0))        # the copies of vertices that something leaves: a few in a hundred
    order = known[np.argsort(im[known], kind='stable')]      # the copies of every old vertex, one after the other
    copies = np.bincount(im[known], minlength=nold)
    at = np.concatenate([[0], np.cumsum(copies)])[:-1]
    n = copies[osrc]
    k = np.repeat(np.arange(len(r)), n)
    v = order[at[osrc][k] + np.arange(len(k)) - np.repeat(np.concatenate([[0], np.cumsum(n)])[:-1], n)]
    b, bits = byte[k].astype(np.int64), od['blk'][osrc].astype(np.int64)
    silent = ((bits >> 30 & byte >> 6 | bits >> 31 & byte >> 7) & 1 > 0)[k]      # its low bits are the number of the step, not a column
    b = np.where(up[v], np.where(silent, b & 63, fl[b & 63]) | ((b >> 6) & 1) << 7 | (b >> 7) << 6, b).astype(np.uint8)
    e = places(deg, first, c, v, b)
    ok = e >= 0                                              # some copies have lost the row: no infinite path goes on there
    e, v, P = e[ok], v[ok], (m / out[osrc])[k[ok]]
    del k, b, ok, silent
    to = dst[e] & 0x7FFFFFFF
    S = np.unique(np.concatenate([v, to]))                   # the vertices that count, by numbers of their own
    pi = np.where(im[S] >= 0, out[im[S]] / np.maximum(copies[im[S]], 1), 0.0)
    v, to = np.searchsorted(S, v), np.searchsorted(S, to)
    for _ in range(steps):
        pi = np.bincount(to, pi[v] * P, len(S))
    o = np.argsort(e)
    return e[o], (pi[v] * P).astype(np.float32)[o]


def from_period_two(op, T, cert, tab, sweeps=0, low=0.0):
    """A start from a period-2 certificate (search/strip_implicit_lp.py, SAVE=) of the table under the sea.

    Its window term is booked on (a, b, c) when c is read, here on (a', a, b): so h(here) = h(there) + f(a', a, b), phi and f are the same.  Both programmes put chi on b.
    Vertices with a pair outside the sea start at `low`.  (Raising them to what their rows ask for does not settle: without potentials there are cycles of windows with chi = 1 at defects.)"""
    from strip_marked import iso
    import strip_sym as SY
    from gol_density import strips as S
    Z, ed = np.load(cert), op.ed
    P2 = np.load(tab)['tab'].astype(np.int64)
    assert Z['phi'].shape == P2.shape
    swp, swc = [(np.array([((g & 3) << 2) | (g >> 2) for g in range(16)])), np.array([((d & 7) << 3) | (d >> 3) for d in range(64)])]
    ss = iso(P2, P2, swp)
    key, sea = ed['key'], T['sea'].astype(np.int64)
    fc = np.array([SY.flip_col(d) for d in range(64)])
    mk = lambda a, b, p, q: a.astype(np.uint64) << np.uint64(56) | b.astype(np.uint64) << np.uint64(50) | p.astype(np.uint64) << np.uint64(25) | q.astype(np.uint64)   # noqa: E731
    kz, hz = Z['key'], Z['h']
    assert (kz[1:] > kz[:-1]).all()
    f = np.full(1 << 18, 0.0)
    let = np.array([S.window_letters(int(w)) for w in Z['W']], dtype=np.int64)
    f[(let[:, 0] << 12) | (let[:, 1] << 6) | let[:, 2]] = Z['f']
    h, hit, n = np.full(len(key), low), 0, 0
    for i in range(0, len(key), 1 << 24):
        k = key[i:i + (1 << 24)]
        a, b, p, q = (((k >> np.uint64(s)) & np.uint64(m)).astype(np.int64) for s, m in ((56, 63), (50, 63), (25, 0x1FFFFFF), (0, 0x1FFFFFF)))
        p, q = sea[p], sea[q]
        j = np.flatnonzero((p >= 0) & (q >= 0))
        a, b, p, q = a[j], b[j], p[j], q[j]
        x = np.minimum.reduce([mk(a, b, p, q), mk(swc[a], swc[b], ss[p], ss[q]), mk(fc[a], fc[b], q, p), mk(swc[fc[a]], swc[fc[b]], ss[q], ss[p])])
        at = np.minimum(np.searchsorted(kz, x), len(kz) - 1)
        ok = kz[at] == x
        h[i + j[ok]] = hz[at[ok]] + f[(ed['blk'][i + j[ok]].astype(np.int64) >> 6) & 0x3FFFF]
        hit, n = hit + int(ok.sum()), n + len(j)
    say(f'period-2 point: eta {float(Z["eta"]):.2e}; {hit} of {n} sea vertices are in its graph, {len(key)} in all')
    y = np.zeros(op.nv)
    y[op.o_h:op.o_p] = h
    reps = op.full[0]
    st, e = sea[reps >> 6], reps & 63
    y[op.o_p:op.o_u] = np.where((st >= 0) & (e < 16), Z['phi'][np.maximum(st, 0), e & 15], 0)
    x_, y_, m_ = planes(op.cosets)
    y[op.o_u:op.o_u + op.o_theta] = np.where(m_ == 0, f[(op.cosets >> 9)], 0)
    if sweeps:
        y = op.grow(y, sweeps, 0.0)
    v = op.viol(y)
    say(f'  worst violation {v[1]:.2e}, sum of squares {v[0]:.2e}')
    return y


def load_table(graph):
    K = int(np.fromfile(graph + '.tab', dtype=np.int32, count=1)[0])
    T = dict(tab=np.fromfile(graph + '.tab', dtype=np.int32, offset=4).reshape(K, 64), last=np.fromfile(graph + '.last', dtype=np.int32))
    if os.path.exists(graph + '.table.npz'):
        Z = np.load(graph + '.table.npz')
        assert np.array_equal(Z['tab'], T['tab'])
        T.update({f: Z[f] for f in Z.files})
    return T


def main():
    graph, out = sys.argv[1:3]
    T, ed = load_table(graph), MG.load(graph)
    E = os.environ.get
    op = MarkedOp(ed, T, tw=int(E('TIME_WIDTH', '0')))
    warm = {}
    if E('WARM'):                                             # WARM=point.npz WARM_GRAPH=its graph: this table refines that one (T['old'])
        if E('WARM_SEA'):                                     # WARM_SEA=table.npz: the sea's table with `old`, its states over those of the sea under the other graph (search/strip_joint_table.py)
            T['old'] = state_map(T, load_table(E('WARM_GRAPH')), np.load(E('WARM_SEA'))['old'])
        y0, mu0, om = lift(op, T, E('WARM'), E('WARM_GRAPH'))
        warm = dict(y0=y0, mu0=mu0)
        v = op.viol(y0)
        say(f'start: eta {y0[0]:.7f}, worst violation {v[1]:.1e}, mass of the lifted multipliers {mu0.sum():.6f}')
        os.environ.setdefault('OMEGA0', str(om))
    if E('SEA_CERT') and not (E('CKPT') and os.path.exists(E('CKPT'))):      # SEA_CERT=certificate SEA_TABLE=its table: start the sea from period 2
        warm = dict(y0=from_period_two(op, T, E('SEA_CERT'), E('SEA_TABLE')))
    ck = E('CKPT')                                            # CKPT=file.npz, CKPT_EVERY (seconds): a solve that was cut off goes on from there
    if ck and os.path.exists(ck):
        z = np.load(ck)
        assert len(z['y']) == op.nv and len(z['mu']) == op.N, 'the checkpoint belongs to another graph'
        warm = dict(y0=z['y'], mu0=z['mu'], it0=int(z['iterations']))
        os.environ['OMEGA0'] = str(float(z['omega']))
        say(f'going on at iteration {warm["it0"]}, kkt {float(z["kkt"]):.2e}')
    if ck:
        def checkpoint(y, mu, info):
            np.savez(ck + '.tmp.npz', y=y, mu=mu, **{q: info[q] for q in ('iterations', 'omega', 'kkt', 'primal', 'dual')})
            os.replace(ck + '.tmp.npz', ck)
        warm.update(checkpoint=checkpoint, checkpoint_every=float(E('CKPT_EVERY', '1800')))
    fix = float(E('FIX_ETA')) if E('FIX_ETA') else None       # FIX_ETA=v (above the value): no minimum, only a point that satisfies every row at eta = v, from the warm point without its multipliers
    if fix is not None:
        op.chi -= fix
        if not (ck and os.path.exists(ck)):
            warm['mu0'] = None
        warm['fixed'] = True
    res = FL.solve(op, tol=float(E('TOL', '1e-5')), max_iter=int(E('MAXIT', '20000')), omega0=float(E('OMEGA0', '1e-3')), omega_min=float(E('OMEGA_MIN', '3e-5')), log=lambda m: print(m, flush=True), log_every=float(E('LOG_EVERY', '15')),
                   time_limit=float(E('LIMIT', '0')) or None, **warm)
    say(f'card: at most {op.torch.cuda.max_memory_allocated(op.dev) / 1e9:.2f} GB allocated, {op.torch.cuda.max_memory_reserved(op.dev) / 1e9:.2f} GB reserved')
    if fix is not None:
        op.chi += fix
        res.y[0] = res.primal_obj = res.dual_obj = fix        # not the value of the programme: the value of this point is what counts (search/marked_work_exact.py value)
    v = op.viol(res.y)
    op.m.copy_(op.torch.as_tensor(res.mu))
    op.accumulate(FL.ATMU, None)
    M = op.gG[op.gi]
    bad = op.torch.as_tensor((op.codes >> 4) & 1, device=op.dev)      # the mark of the middle cell of column a
    if fix is not None:
        M = M + 1e-300                                        # the multipliers may all be 0
    say(f'eta = {res.primal_obj:.7f} (dual {res.dual_obj:.7f}, kkt {res.kkt:.1e}, {res.iterations} iterations); worst violation {v[1]:.1e}; F(F(x)) != x at {float((M * bad).sum() / M.sum()):.5f} of the cells')
    op.save(out, res, T)


if __name__ == '__main__':
    main()
