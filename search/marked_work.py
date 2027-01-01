"""The marked strip programme (search/marked_lp.py) on graphs whose rows do not fit on the card: the rows stay in main memory, the LP is solved on a working set (2026-12-27, ROADMAP P.2).

Measured on 404.8 M rows: at a solution 5 % of the rows have slack < 0.01, and 0.2 % a positive multiplier.  One round:
  1. h outside the working set ("rest") is lowered by DROP and raised again to what the rows ask for (h(v) = max of h(t) + w), so a path through the rest is as tight as it has to be;
  2. a pass over all rows: the largest violation, how many rows are nearly tight, and the rows with slack < theta;
  3. of these only the ones between vertices that have both a row in and a row out stay: a multiplier is a circulation, so the others carry none;
  4. the LP on them, from the point and the multipliers of the last round, for ITERS iterations; the unknowns that it reads go back to the point.
MOVE: phi, u and Theta may change by that much a round.  Without it the small programme drives unknowns away that rows outside read (404.8 M rows, 2.5 M in the set: the
largest violation outside went 0.0008, 2.5, 21 in three rounds).
f keeps a column for every image of a block that is read (whole=True), so f sums to 0 over the images in the whole programme too.

The dual of a working set is a dual of the whole LP (multiplier 0 elsewhere); its primal value is not: what counts is eta plus the violations that step 2 finds on all rows.

usage: marked_work.py GRAPH STATE.npz        STATE is made by the first call and written after every round
env START='P2' (SEA_CERT= SEA_TABLE=) or START='a.npz:graphA b.npz:graphB ...' (their mean, the rest from period 2), ROUNDS, ITERS='4000 8000 ...', THETA=0.04, MAXROWS, CARD=15.3e9 (bytes for the LP), DROP=0.05, SWEEPS=40, MOVE=0.005 (0: no bound)"""
import ctypes
import math
import os
import sys
import time
import weakref

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG            # noqa: E402
import marked_lp as ML               # noqa: E402
import strip_fast_lp as FL           # noqa: E402
import strip_sym as SY               # noqa: E402

E = os.environ
T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731
FOUR = min(int(E.get('TIME_WIDTH') or 0), 0)              # marked_lp.FourTies
NB = 1 << 27                              # blocks: 18 bits of letters, 9 marks
_space = {}


def phi_space(tab, f=ML.phi_space):       # the same for every working set
    if id(tab) not in _space:
        _space[id(tab)] = f(tab)
    return _space[id(tab)]


ML.phi_space = phi_space


class Point:
    """eta, h on all vertices, phi on all (state, letter), u on all blocks (f = u - the mean of u over the eight images), Theta by the smallest image of the pair block"""

    def __init__(self, nv, K):
        self.eta, self.h, self.phi, self.u, self.theta = 0.0, np.zeros(nv), np.zeros(64 * K), np.zeros(NB), np.zeros(1 << 18)
        self.wide = np.zeros(len(ML.FourTies.columns(FOUR)[2])) if FOUR else None      # the ties on four columns
        self.e, self.mu, self.omega, self.core, self.it = np.zeros(0, np.int64), np.zeros(0, np.float32), None, np.zeros(nv, dtype=bool), 0

    F = ('eta', 'h', 'phi', 'u', 'theta', 'e', 'mu', 'omega', 'core', 'it', 'wide')

    def save(self, path, **more):
        np.savez(path + '.tmp.npz', **{f: getattr(self, f) for f in self.F if getattr(self, f) is not None}, **more)
        os.replace(path + '.tmp.npz', path)

    @classmethod
    def load(cls, path):
        Z, o = np.load(path), cls.__new__(cls)
        for f in cls.F:
            setattr(o, f, (Z[f] if Z[f].ndim else Z[f].item()) if f in Z.files else None)
        assert (o.wide is None) == (not FOUR) and (not FOUR or len(o.wide) == len(ML.FourTies.columns(FOUR)[2])), 'a state with other ties'
        return o


def pinned(t, n, dtype):
    """an empty tensor on the host that the card reads directly.  torch's own pinned memory comes in powers of two: 43 GB for the 22 GB of 4.47e9 rows (2026-12-28), and the job was near its limit"""
    if n < 1 << 26:
        return t.empty(n, dtype=dtype, pin_memory=True)
    x, rt = t.empty(n, dtype=dtype), t.cuda.cudart()
    if int(rt.cudaHostRegister(x.data_ptr(), n * x.element_size(), 0)) == 0:      # if it cannot be had the copies are slower, nothing else
        weakref.finalize(x, rt.cudaHostUnregister, x.data_ptr())
    return x


class Near(ctypes.Structure):
    _fields_ = [('theta', ctypes.c_float)] + [(f, ctypes.c_void_p) for f in ('up', 'also', 'alive', 'cuts')] + [('ncuts', ctypes.c_int64)]


def near_library():
    so, src = (os.path.join(ML.ROOT, *f) for f in (('bin', 'libmarked_near.so'), ('csrc', 'marked_near.cu')))
    assert os.path.exists(so) and os.path.getmtime(so) >= os.path.getmtime(src), 'hpc/tools/build_cuda.sh marked_near'
    return ctypes.CDLL(so)


def short_library():
    so, src = (os.path.join(ML.ROOT, *f) for f in (('bin', 'libmarked_short.so'), ('csrc', 'marked_short.cu')))
    assert os.path.exists(so) and os.path.getmtime(so) >= os.path.getmtime(src), 'hpc/tools/build_cuda.sh marked_short'
    return ctypes.CDLL(so)


STAYS = float(E.get('STAYS', '4'))                          # a row of an earlier working set stays until its slack is that many times what lets a new one in


class ShortRows(ctypes.Structure):
    _fields_ = [('ne', ctypes.c_int64)] + [(f, ctypes.c_void_p) for f in ('dst', 'w', 'vt')]


class Short:
    """rows of a graph that can matter soon, on the card (csrc/marked_short.cu): made by Full.shortlist.  phi, u and Theta must stay what they were; h may move"""

    def __init__(self, F):
        self.F, self.torch, self.dev, self.lib, self.parts, self.n, self.theta = F, F.torch, F.dev, short_library(), [], 0, 0.0

    def add(self, q, dst, w, vt, words):
        p = lambda a: ctypes.c_void_p(a.data_ptr())          # noqa: E731
        self.parts.append((q[0], q[1], q[2], ShortRows(len(dst), p(dst), p(w), p(vt)), words, (dst, w, vt)))
        self.n += len(dst)

    def settle(self, h, sweeps, rest=None, tol=1e-6, stall=0):
        """h rises by these rows alone, piece after piece, each seeing what the ones before it did; the rest as in Full.settle: (sweeps, largest rise of the last one).  stall: there are violated cycles, and
        all vertices rise at once: piece after piece a cycle gained several of its steps in one sweep, h rose unevenly, and with 56 pieces twice as many rows were violated (2026-12-30)"""
        t, was = self.torch, []
        for i in range(sweeps):
            tops, wait = [], []
            for v, w, _, rows, *_ in self.parts:
                up = t.zeros(w - v, dtype=t.float32, device=self.dev)
                assert self.lib.short_grow(ctypes.byref(rows), ctypes.c_void_p(h.data_ptr()), ctypes.c_void_p(up.data_ptr() - 4 * v)) == 0
                if rest is not None:
                    up *= rest[v:w]
                if stall:
                    wait.append((v, w, up))
                else:
                    h[v:w] += up
                tops.append(up.max())
            for v, w, up in wait:
                h[v:w] += up
            del wait
            was.append(float(t.stack(tops).max()))
            if was[-1] < tol or (stall and i >= stall and was[-1] > 0.5 * was[-1 - stall]):
                break
        return len(was), was[-1] if was else 0.0

    def core(self, h, theta, up, alive, rounds=2000):
        """what is left of the rows with slack below theta (from the worst row of the vertex; STAYS times that for the rows of an earlier working set, any for those with a multiplier) when vertices without such a row in and out go: (rows, vertices, rounds).
        alive: the vertices to begin with; what is left comes back in it"""
        t, p, m = self.torch, lambda a: ctypes.c_void_p(a.data_ptr()) if a is not None else ctypes.c_void_p(None), FL.count(alive)   # noqa: E731
        how = Near(theta, p(up), p(None), p(alive), p(None), 0)
        for i in range(rounds):
            out, inn, n = t.zeros_like(alive), t.zeros_like(alive), 0
            tiles = [t.zeros((x[3].ne + FL.TILE - 1) // FL.TILE, dtype=t.int32, device=self.dev) for x in self.parts]
            for x, k in zip(self.parts, tiles):
                assert self.lib.short_near(ctypes.byref(x[3]), ctypes.byref(how), ctypes.c_float(STAYS * theta), p(h), p(out), p(inn), p(k)) == 0
            n = sum(int(k.sum()) for k in tiles)
            alive &= out & inn
            left, m = m, FL.count(alive)
            if m == left:
                break
        return n, m, i + 1

    def take(self, h, theta, up, alive):
        """these rows, on the host: places in the graph, sources, targets"""
        t, p, got = self.torch, lambda a: ctypes.c_void_p(a.data_ptr()) if a is not None else ctypes.c_void_p(None), []   # noqa: E731
        how = Near(theta, p(up), p(None), p(alive), p(None), 0)
        mark, bit = [t.zeros_like(alive) for _ in range(2)], t.arange(32, device=self.dev, dtype=t.int32)
        for v, w, e0, rows, words, _ in self.parts:
            tiles = t.zeros((rows.ne + FL.TILE - 1) // FL.TILE, dtype=t.int32, device=self.dev)
            assert self.lib.short_near(ctypes.byref(rows), ctypes.byref(how), ctypes.c_float(STAYS * theta), p(h), *map(p, mark), p(tiles)) == 0
            at = t.cumsum(tiles, 0, dtype=t.int64)
            k, x, y, sl = (t.empty(int(at[-1]), dtype=z, device=self.dev) for z in (t.int32, t.int32, t.int32, t.float32))
            at -= tiles
            assert self.lib.short_list(ctypes.byref(rows), ctypes.byref(how), ctypes.c_float(STAYS * theta), p(h), p(at), p(k), p(x), p(y), p(sl)) == 0
            place, b = [], words.to(self.dev)                # the places of the bits that are set
            for a in range(0, len(b), 1 << 20):
                place.append(((b[a:a + (1 << 20), None] >> bit & 1).ravel().nonzero().ravel() + 32 * a).int())
            place = t.cat(place)
            assert len(place) == rows.ne
            got.append((place[k].cpu().numpy().astype(np.int64) + e0, x.cpu().numpy(), y.cpu().numpy()))
        return [np.concatenate([g[i] for g in got]) for i in range(3)]


def list_library(wide=False):
    """wide: with vertex numbers of 32 bits without a sign (csrc/marked_wide.cu)"""
    name = 'marked_wide' if wide else 'marked_lists'
    so, src = os.path.join(ML.ROOT, 'bin', f'lib{name}.so'), [os.path.join(ML.ROOT, 'csrc', f) for f in ('marked_lists.cu', 'marked_target.h')]
    assert os.path.exists(so) and os.path.getmtime(so) >= max(map(os.path.getmtime, src)), 'hpc/tools/build_cuda.sh ' + name
    return ctypes.CDLL(so)


class Listed:
    """rows with small slack as lists (place, source, target, slack), made by Full.listed on the host; upload() puts all but the places on the card once h and the rest of the point have left it.  The choice of
    the rows as with a Short, 12 bytes for each row that counts and none for the others, so for tables of which a shortlist has no room (7.45e9 rows, 3.0e8 vertices: the first rows of the vertices alone took
    half of it, 2026-12-30)"""

    def __init__(self, F, wide=False):
        self.torch, self.dev, self.lib, self.parts, self.n, self.theta = F.torch, F.dev, list_library(wide), [], 0, 0.0
        self.number = np.uint32 if wide else np.int32       # of sources and targets on the host

    def upload(self):
        self.parts = [(e0, k, *(a.to(self.dev) for a in rest)) for e0, k, *rest in self.parts]

    def trim(self, part, theta, alive, out, inn, words=None):
        p, n = lambda a: ctypes.c_void_p(a.data_ptr() if a is not None else None), self.torch.zeros(1, dtype=self.torch.int64, device=self.dev)      # noqa: E731
        _, _, x, y, sl = part
        assert self.lib.list_trim(ctypes.c_int64(len(x)), p(x), p(y), p(sl), ctypes.c_float(theta), p(alive), p(out), p(inn), p(words), p(n)) == 0
        return n

    def core(self, h, theta, up, alive, rounds=2000):
        """Short.core; h and up are in the slacks"""
        m = FL.count(alive)
        for i in range(rounds):
            out, inn = (self.torch.zeros_like(alive) for _ in range(2))
            n = sum(int(k) for k in [self.trim(x, theta, alive, out, inn) for x in self.parts])
            alive &= out & inn
            left, m = m, FL.count(alive)
            if m == left:
                break
        return n, m, i + 1

    def take(self, h, theta, up, alive):
        """Short.take"""
        t, got, bit = self.torch, [], self.torch.arange(32, device=self.dev, dtype=self.torch.int32)
        for x in self.parts:
            words = t.zeros((len(x[2]) + 31) // 32, dtype=t.int32, device=self.dev)
            n = int(self.trim(x, theta, alive, None, None, words))
            i = t.cat([((words[a:a + (1 << 20), None] >> bit & 1).ravel().nonzero().ravel() + 32 * a).int() for a in range(0, len(words), 1 << 20)]) if n else t.zeros(0, dtype=t.int32, device=self.dev)
            assert len(i) == n
            got.append((x[1][i.cpu().long()].numpy().astype(np.int64) + x[0], x[2][i].cpu().numpy().view(self.number), x[3][i].cpu().numpy().view(self.number)))
        return [np.concatenate([g[i] for g in got]) for i in range(3)]


class Marks:
    """0, 1 or 2 for every row in 2 bits instead of a byte: 15 GB less for 2e10 rows.  Used like the tensor of bytes that Full.also is otherwise: [e0:e1].to(card), [rows] = x (rows ascending), [:] = 0, clamp_(max=1)"""

    def __init__(self, torch, n):
        self.torch, self.n, self.a = torch, n, pinned(torch, n // 4 + 1, torch.uint8)
        self.a.zero_()

    def __len__(self):
        return self.n

    def __getitem__(self, s):
        return MarksOf(self, s.start or 0, self.n if s.stop is None else s.stop)

    def __setitem__(self, rows, x):
        if isinstance(rows, slice):
            assert rows == slice(None) and x == 0
            self.a.zero_()
            return
        a, rows = self.a.numpy(), np.asarray(rows)
        for i in range(0, len(rows), 1 << 25):
            r = rows[i:i + (1 << 25)]
            b, s = r >> 2, ((r & 3) << 1).astype(np.uint8)
            assert (np.diff(r) > 0).all()
            at = np.flatnonzero(np.concatenate([[True], b[1:] != b[:-1]]))
            b = b[at]
            a[b] = a[b] & ~np.bitwise_or.reduceat(np.uint8(3) << s, at) | np.bitwise_or.reduceat(np.uint8(x) << s, at)

    def clamp_(self, max):
        assert max == 1
        a = self.a.numpy()
        for i in range(0, len(a), 1 << 26):
            y = a[i:i + (1 << 26)]
            y[:] = (y | y >> 1) & 0x55
        return self

    def bits(self):
        """np.packbits of the marks that are not 0"""
        out = []
        for e in range(0, self.n, 1 << 27):
            out.append(np.packbits(self[e:min(self.n, e + (1 << 27))].to('cpu').numpy()))
        return np.concatenate(out)


def marks(F, bits=None):
    """no marks yet, or 1 where np.packbits of the marks has a bit: Marks where rows are chosen by Full.choose or slim_choose, bytes elsewhere"""
    t = F.torch
    if not E.get('SHORT', '0') == '1' or E.get('DETOUR'):
        return t.zeros(F.N, dtype=t.uint8) if bits is None else t.as_tensor(np.unpackbits(bits, count=F.N))
    out = Marks(t, F.N)
    if bits is not None:                                     # a row to a bit, the first in the highest; here two bits, the first in the lowest
        two = np.array([sum((b >> 7 - j & 1) << 2 * j for j in range(8)) for b in range(256)], dtype='<u2')
        a = out.a.numpy()
        for i in range(0, len(bits), 1 << 26):
            x = two[bits[i:i + (1 << 26)]].view(np.uint8)[:len(a) - 2 * i]
            a[2 * i:2 * i + len(x)] = x
    return out


class MarksOf:
    def __init__(self, m, e0, e1):
        self.m, self.e0, self.e1 = m, e0, e1

    def to(self, dev, non_blocking=False):
        t, e0, e1 = self.m.torch, self.e0, self.e1
        a = self.m.a[e0 >> 2:(e1 + 3) >> 2].to(dev, non_blocking=non_blocking)
        out = t.empty((len(a), 4), dtype=t.uint8, device=a.device)
        for j in range(4):
            t.bitwise_and(a >> 2 * j, 3, out=out[:, j])
        return out.view(-1)[e0 & 3:(e0 & 3) + e1 - e0]


class Full:
    """all rows, in main memory; they go through the card in pieces"""

    def __init__(self, graph, dev='cuda:0', piece=1 << 27):
        import torch
        self.torch, self.dev, self.lib = torch, dev, ML.library()
        self.nv, self.N = (int(x) for x in np.fromfile(graph + '.meta', dtype=np.int64)[:2])
        self.K = int(np.fromfile(graph + '.tab', dtype=np.int32, count=1)[0])
        rd = lambda e, dt: np.fromfile(f'{graph}.{e}', dtype=dt)   # noqa: E731
        self.key, self.deg, self.blk = rd('key', np.uint64), rd('deg', np.uint16), rd('blk', np.uint32)
        self.wide = self.nv >= 1 << 31 or E.get('VID32', '0') == '1'
        self.first = np.concatenate([[0], np.cumsum(self.deg, dtype=np.int64)])
        assert self.first[-1] == self.N and (self.deg > 0).all() and self.nv < (1 << 32) - 1
        self.c, stored, self.graph = pinned(torch, self.N, torch.uint8), os.path.exists(graph + '.dst'), graph
        self.dst = pinned(torch, self.N, torch.int32) if stored else None
        for t, e in ((self.c, 'c'), (self.dst, 'dst'))[:1 + stored]:
            with open(f'{graph}.{e}', 'rb', buffering=0) as f:
                b, o = memoryview(t.numpy()).cast('B'), 0
                while o < len(b):
                    o += f.readinto(b[o:o + (1 << 30)])
        if stored:
            assert self.nv < 1 << 31
            self.dst.numpy()[self.first[:-1]] |= np.int32(-(1 << 31))
        else:                                                # 1 byte a row in main memory; the targets are worked out where they are needed (csrc/marked_target.h)
            self.lazy = MG.Targets(graph, self.key, self.deg, self.blk, self.c.numpy(), self.first)
        self.finish(piece)
        say(f'{self.nv} vertices, {self.N} rows in main memory, {len(self.pieces)} pieces' + ('' if stored else '; targets are worked out'))

    lazy = tg = None
    wide = False                                             # the passes of slim_choose and slim_settled with vertex numbers of 32 bits without a sign (2026-12-31); those of the other methods have 31

    def targets(self, e=None):
        """the targets of the rows e on the host; without e: something that gives them when it is indexed"""
        d = self.lazy if self.dst is None else self.dst.numpy()
        return d if e is None else MG.plain(d[e])

    def rows_of(self, q, ks=None, bs=None, wide=False):
        """bytes and targets of a piece on the card; ks, bs: keys and blocks of its sources there.  The sign bit of a target says that its row is the first of a vertex; wide: no such marks (flags() has them)"""
        assert wide or self.nv < 1 << 31, 'vertex numbers have 31 bits here'
        t, dev, p = self.torch, self.dev, lambda a: ctypes.c_void_p(a.data_ptr())      # noqa: E731
        v, w, e0, e1, _ = q
        c = self.c[e0:e1].to(dev, non_blocking=True)
        if self.dst is not None:
            d = self.dst[e0:e1].to(dev, non_blocking=True)
            return c, d & 0x7FFFFFFF if wide else d
        if self.tg is None:                                  # 4 bytes a vertex, 384 a state
            z, low = self.lazy, t.empty(self.nv, dtype=t.int32, device=dev)
            for a in range(0, self.nv, 1 << 26):
                low[a:a + (1 << 26)] = (t.as_tensor(self.key[a:a + (1 << 26)].view(np.int64), device=dev) & 0x1FFFFFF).int()
            self.tg = [low] + [t.as_tensor(x, device=dev) for x in (z.tab, z.run.view(np.int32), *z.small)]
        if ks is None:
            ks, bs = t.as_tensor(self.key[v:w].view(np.int64), device=dev), t.as_tensor(self.blk[v:w].view(np.int32), device=dev)
        deg = t.as_tensor(self.deg[v:w].astype(np.int32), device=dev)
        d, miss = t.repeat_interleave(deg, output_size=e1 - e0).int(), t.zeros(1, dtype=t.int32, device=dev)
        if not wide:
            d[t.cumsum(deg, 0) - deg] |= -(1 << 31)
        T = self.lazy.Tg(p(ks), p(bs), *map(p, self.tg))
        assert list_library(wide).targets_fill(ctypes.byref(T), ctypes.c_int64(e1 - e0), p(c), p(d), p(miss)) == 0 and int(miss) == 0, 'a row leads to no vertex'
        return c, d

    def flags(self, q):
        """a bit for every row of a piece that is the first of its vertex, by words of 32, on the card"""
        t, (v, w, e0, e1, _) = self.torch, q
        at = t.as_tensor(self.first[v:w] - e0, device=self.dev)
        words = t.zeros((e1 - e0 + 31) // 32, dtype=t.int32, device=self.dev)
        return words.index_add_(0, at >> 5, t.ones(1, dtype=t.int32, device=self.dev) << (at & 31).int())      # different bits, so the sum is the union

    def finish(self, piece):
        """the pieces and the small tables, once the rows are there"""
        from gol_density import strips as S
        torch, dev = self.torch, self.dev
        self.piece, self.pieces, v = piece, [], 0
        while v < self.nv:
            w = int(np.searchsorted(self.first, self.first[v] + piece, side='right')) - 1
            e0, e1 = int(self.first[v]), int(self.first[w])
            self.pieces.append((v, w, e0, e1, (np.searchsorted(self.first[v:w] - e0, np.arange(0, e1 - e0, FL.TILE)) - 1 + v).astype(np.uint32).view(np.int32)))
            v = w
        TOP, BOT = S._topbot()
        t_ = lambda x, dt: torch.as_tensor(np.asarray(x), device=dev).to(dt)   # noqa: E731
        self.top, self.tb = t_(TOP, torch.uint8), t_([SY.flip_pair(int(g)) for g in BOT], torch.uint8)
        w = np.arange(1 << 18)
        x, y = [(w >> 12) >> s & 7 | ((w >> 6) >> s & 7) << 3 | (w >> s & 7) << 6 for s in (0, 3)]
        n = np.array([bin(i).count('1') for i in range(512)])[y & ~16]
        self.own = t_(((n == 3) | ((y >> 4 & 1 == 1) & (n == 2))) ^ (x >> 4 & 1 == 1), torch.uint8)
        self.moves = [torch.as_tensor(m, device=dev) for m in ML.MOVES]
        self.pair = torch.as_tensor(ML.pair_class(w & 511, w >> 9), device=dev)
        self.kd = self.pd = None

    def part(self, ok, alive):
        """the rows of the blocks `ok` (and the silent ones) between vertices `alive`, as a graph of its own, numbered anew in the same order: a pass over it costs what its rows cost"""
        t, dev, new = self.torch, self.dev, Full.__new__(Full)
        self.only(None)
        self.attach()
        ids = alive.nonzero().ravel().numpy()
        new.torch, new.dev, new.lib, new.K, new.nv = t, dev, self.lib, self.K, len(ids)
        new.key, new.blk, new.ids = self.key[ids], self.blk[ids], ids
        ok, live, own, got, deg = ok.to(dev), alive.to(dev), self.own.bool(), [], t.zeros(self.nv, dtype=t.int32, device=dev)
        num = t.cumsum(live, 0, dtype=t.int32) - 1
        for v, w, e0, e1, _ in self.pieces:
            c, d = self.rows_of((v, w, e0, e1, None))
            src, cs, ds = t.cumsum(d < 0, 0, dtype=t.int32) - 1 + v, [], []
            for a in range(0, e1 - e0, 1 << 26):
                q = slice(a, a + (1 << 26))
                x, y, by = src[q], d[q] & 0x7FFFFFFF, c[q].int()
                b, mp, mq = self.pd[x], by >> 6 & 1, by >> 7
                win = own[(self.kd[x] >> 50 & 0x3FFF) << 6 | (by & 63).long()].int()
                keep = (((b >> 30 & 1 & mp) | (b >> 31 & 1 & mq)) > 0) | ok[((b & 0x3FFFFFFF) << 3 | mp | win << 1 | mq << 2).long()]
                k = (keep & live[x] & live[y]).nonzero().ravel()
                deg[v:w] += t.bincount(x[k] - v, minlength=w - v).int()
                cs.append(c[q][k].cpu()), ds.append(num[y[k]].cpu())
            got.append((t.cat(cs), t.cat(ds)))
            del c, d, src
        new.deg = deg.cpu().numpy()[ids].astype(np.uint16)
        del ok, live, num, deg
        self.detach()
        new.first = np.concatenate([[0], np.cumsum(new.deg, dtype=np.int64)])
        new.N = sum(len(c) for c, _ in got)
        assert new.first[-1] == new.N and (new.deg > 0).all()
        new.c, new.dst = pinned(t, new.N, t.uint8), pinned(t, new.N, t.int32)
        o = 0
        while got:
            c, d = got.pop(0)
            new.c[o:o + len(c)], new.dst[o:o + len(c)] = c, d
            o += len(c)
        new.dst.numpy()[new.first[:-1]] |= np.int32(-(1 << 31))
        new.finish(self.piece)
        return new

    def write(self, out, graph):
        """the files of csrc/marked_orbits.c; graph: one with the same table"""
        np.array([self.nv, self.N], dtype=np.int64).tofile(out + '.meta')
        self.key.tofile(out + '.key'), self.deg.tofile(out + '.deg'), self.blk.tofile(out + '.blk'), self.c.numpy().tofile(out + '.c')
        if self.dst is not None:
            with open(out + '.dst', 'wb') as f:
                for a in range(0, self.N, 1 << 28):
                    (self.dst.numpy()[a:a + (1 << 28)] & 0x7FFFFFFF).astype(np.uint32).tofile(f)
        for e in ('tab', 'last', 'table.npz'):
            if os.path.exists(f'{graph}.{e}') and not os.path.exists(f'{out}.{e}'):
                os.symlink(os.path.realpath(f'{graph}.{e}'), f'{out}.{e}')

    def places(self, v, c):
        """the places of the rows (vertex, byte of the letter), -1: there is none"""
        cc, e = self.c.numpy(), np.full(len(v), -1, dtype=np.int64)
        for j in range(int(self.deg.max())):                 # the j-th row of the vertex
            k = np.flatnonzero((e < 0) & (j < self.deg[v]))
            if not len(k):
                break
            hit = cc[self.first[v[k]] + j] == c[k]
            e[k[hit]] = self.first[v[k[hit]]] + j
        return e

    def attach(self):
        if self.kd is None:
            self.kd, self.pd = self.torch.as_tensor(self.key.view(np.int64), device=self.dev), self.torch.as_tensor(self.blk.view(np.int32), device=self.dev)
            if self.alive is not None:                       # rows of vertices that are not there read block NB, whose weight is -1e6
                self.pd[~self.alive.to(self.dev)] = NB >> 3

    slices = None                                            # keys and blocks (12 bytes a vertex) go to the card with the pieces (2026-12-30); None: from 4e8 vertices on
    alive = None                                             # vertices whose rows count (a mask on the host), None: all

    def only(self, alive):
        self.detach()
        self.alive = alive

    def detach(self):
        self.kd = self.pd = self.tg = None
        self.torch.cuda.empty_cache()

    def allowed(self, win):
        """blocks (x, y, z) with both windows in the set `win` (by x | y << 9), on the card"""
        t = self.torch
        w, out = t.as_tensor(win, device=self.dev), t.empty(NB, dtype=t.bool, device=self.dev)
        for i in range(0, NB, 1 << 24):
            x, y, m = ML.planes(t.arange(i, i + (1 << 24), device=self.dev))
            out[i:i + (1 << 24)] = w[x | y << 9] & w[y | (x ^ m) << 9]
        return out

    def prune(self, ok, log=say):
        """csrc/marked_prune.c on the card, for the rows of the blocks `ok`: vertices with no row in or no row out go, then blocks of which an image is read by no row left, until nothing changes.
        Returns (blocks, vertices) that stay."""
        t, dev = self.torch, self.dev
        self.only(None)
        self.attach()                                        # the passes below read self.kd and self.pd themselves
        ok, alive, own = ok.to(dev).clone(), t.ones(self.nv, dtype=t.bool, device=dev), self.own.bool()
        P = t.full((64 * self.K,), 0.25, dtype=t.float64, device=dev)          # so a row between vertices that are there has r > 0 if it is silent or its block is ok
        n, idle, i = self.nv, False, 0
        while True:
            blocks = idle or i % 8 == 7
            G, h = t.where(ok, 1.0, -9.0).double(), t.where(alive, 0.0, -20.0).double()
            out, inn, read = t.zeros_like(alive), t.zeros_like(alive), t.zeros(NB if blocks else 1, dtype=t.bool, device=dev)

            def each(q, r, c, d):
                src = t.cumsum(d < 0, 0, dtype=t.int32) - 1 + q[0]
                for a in range(0, len(r), 1 << 26):
                    k = (r[a:a + (1 << 26)] > 0).nonzero().ravel() + a
                    s = src[k]
                    k = k[alive[s]]
                    s = src[k]
                    out[s] = True
                    inn[d[k] & 0x7FFFFFFF] = True
                    if blocks:
                        b, by = self.pd[s], c[k].int()
                        mp, mq = by >> 6 & 1, by >> 7
                        sil = (b >> 30 & 1 & mp) | (b >> 31 & 1 & mq)
                        w = own[(self.kd[s] >> 50 & 0x3FFF) << 6 | (by & 63).long()].int()
                        read[(((b & 0x3FFFFFFF) << 3 | mp | w << 1 | mq << 2)[sil == 0]).long()] = True
            self.sweep(FL.RESID, h, P, G, each=each)
            del G, h
            alive &= out & inn
            m, lost = FL.count(alive), 0
            if blocks:
                for a in range(0, NB, 1 << 24):              # the graph is folded by the flip (move 1): a block stands for its flip too
                    x, y, k = ML.planes(t.arange(a, a + (1 << 24), device=dev))
                    q = self.moves[1]
                    read[ML.join(q[x], q[y], q[k])[read[a:a + (1 << 24)]]] = True
                good = read.clone()
                for a in range(0, NB, 1 << 24):
                    x, y, k = ML.planes(t.arange(a, a + (1 << 24), device=dev))
                    for q in self.moves[1:]:
                        good[a:a + (1 << 24)] &= read[ML.join(q[x], q[y], q[k])]
                lost = int((read & ~good).sum())
                ok = good
            if idle and m == n and not lost:
                break
            idle = m == n and not blocks
            n, i = m, i + 1
        log(f'  pruned in {i + 1} passes: {n} vertices, {int(ok.sum())} blocks')
        return ok.cpu(), alive.cpu()

    def dense(self, pt, with_h=True):
        """what the rows read of a point, on the card: h (or None), P, G"""
        t, dev = self.torch, self.dev
        u, th = t.as_tensor(pt.u, device=dev), t.as_tensor(pt.theta, device=dev)[self.pair]
        G = t.full((NB + 8 + (ML.FourTies.SIZE if FOUR else 0),), -1e6, dtype=t.float64, device=dev)
        if FOUR:
            at, sg, _ = ML.FourTies.columns(FOUR)
            G[NB + 8:] = t.as_tensor(pt.wide, device=dev)[t.as_tensor(at, device=dev)] * t.as_tensor(sg, device=dev)
        for i in range(0, NB, 1 << 24):
            code = t.arange(i, i + (1 << 24), device=dev)
            x, y, m = ML.planes(code)
            s = t.zeros(len(code), dtype=t.float64, device=dev)
            for q in self.moves:
                s += u[ML.join(q[x], q[y], q[m])]
            G[i:i + (1 << 24)] = u[i:i + (1 << 24)] - s / 8 + th[x | y << 9] - th[y | (x ^ m) << 9] + ((x >> 7) & 1) + ((y >> 7) & 1) - 1 - pt.eta
        return t.as_tensor(pt.h, device=dev) if with_h else None, t.as_tensor(pt.phi, device=dev), G

    def sweep(self, mode, h, P, G, gh=None, stats=None, each=None):
        """a pass over all rows; each(piece, r, dst on the card) after a piece of RESID"""
        t, z = self.torch, ctypes.c_void_p(None)
        p = lambda a: ctypes.c_void_p(a.data_ptr()) if a is not None else z   # noqa: E731
        st = FL.Step(0, 0, 0, 0, 0)
        for q, rows, c, d in self.through():
            out = t.empty(len(d), dtype=t.float32, device=self.dev) if mode == FL.RESID else gh
            assert self.lib.rows_sweep(mode, ctypes.byref(rows), ctypes.byref(st), p(h), p(P), p(G), z, z, z, p(out), z, z, p(stats)) == 0
            if each is not None:
                each(q, out, c, d)

    def through(self, wide=False):
        """the pieces on the card, one after the other: (piece, what a kernel reads of it, letters, targets); wide: for the kernels of list_library(True)"""
        t = self.torch
        slices = self.kd is None and (self.nv > 4e8 if self.slices is None else self.slices)
        if not slices:
            self.attach()
        p = lambda a: ctypes.c_void_p(a.data_ptr()) if a is not None else ctypes.c_void_p(None)   # noqa: E731
        for q in self.pieces:
            v, w, e0, e1, vt = q
            vt, kd, pd = t.as_tensor(vt, device=self.dev), p(self.kd), p(self.pd)
            if not slices:
                c, d = self.rows_of(q, wide=wide)
            if slices:                                       # a row reads key and block of its source only: those of the piece, addressed as if the array began at vertex 0
                ks, bs = t.as_tensor(self.key[v:w].view(np.int64), device=self.dev), t.as_tensor(self.blk[v:w].view(np.int32), device=self.dev)
                c, d = self.rows_of(q, ks, bs, wide)
                if self.alive is not None:                   # after the targets: they read whether a vertex may wait
                    bs[~self.alive[v:w].to(self.dev)] = NB >> 3
                kd, pd = ctypes.c_void_p(ks.data_ptr() - 8 * v), ctypes.c_void_p(bs.data_ptr() - 4 * v)
            rows = ML.Rows(self.nv, e1 - e0, kd, p(c), p(d), p(vt), p(self.top), p(self.tb), None, None, None, None, p(self.own), pd, NB + 8, int(FOUR < 0))
            rows.first = self.flags(q) if wide else None
            yield q, rows, c, d

    def pick(self, h, P, G, theta, up=None, alive=None, marks=None, count=False, take=False):
        """a pass that picks the rows with slack below theta between vertices `alive` (csrc/marked_near.cu; with torch the picking took 20 times as long as the pass): how many they are, and
        marks = (out, inn): these masks get their sources and targets;  count: (largest residual, rows with slack below every cut) over all rows;  take: for every piece [place in it, source, target,
        slack, start of the piece], on the host.  up, and self.also: see near_core"""
        t, dev, p = self.torch, self.dev, lambda a: ctypes.c_void_p(a.data_ptr()) if a is not None else ctypes.c_void_p(None)
        alive = t.ones(self.nv, dtype=t.bool, device=dev) if alive is None else alive
        out, inn = marks or (t.zeros(self.nv, dtype=t.bool, device=dev) for _ in range(2))
        cuts, hist = t.tensor(self.CUTS, dtype=t.float32, device=dev), t.zeros(len(self.CUTS), dtype=t.int64, device=dev) if count else None
        lib, n, top, got = near_library(), 0, -1e30, []
        for q, rows, c, d in self.through():
            nt = (len(d) + FL.TILE - 1) // FL.TILE
            tiles, tops = t.zeros(nt, dtype=t.int32, device=dev), t.full((nt,), -1e30, dtype=t.float32, device=dev) if count else None
            also = self.also[q[2]:q[3]].to(dev, non_blocking=True) if self.also is not None else None
            how = Near(theta, p(up), p(also), p(alive), p(cuts), len(self.CUTS))
            assert lib.near_pass(ctypes.byref(rows), ctypes.byref(how), p(h), p(P), p(G), p(out), p(inn), p(tiles), p(hist), p(tops)) == 0
            at = t.cumsum(tiles, 0, dtype=t.int64)
            m = int(at[-1])
            n += m
            if count:
                top = max(top, float(tops.max()))
            if take:
                k, x, y, sl = (t.empty(m, dtype=z, device=dev) for z in (t.int32, t.int32, t.int32, t.float32))
                at -= tiles
                assert lib.near_take(ctypes.byref(rows), ctypes.byref(how), p(h), p(P), p(G), p(at), p(k), p(x), p(y), p(sl)) == 0
                got.append([a.cpu() for a in (k, x, y, sl)] + [q[2]])
        return n, (top, hist.tolist()) if count else None, got

    def shortlist(self, h, P, G, theta, rest=None, move=True, spare=0):
        """a pass over all rows: (what h rises by, the rows with slack below theta as a Short, largest residual and counts as in near()).  Slack is counted from the worst row of the vertex.  rest: only these
        vertices rise, and only their rows are taken.  move: h rises at once, piece after piece (then the counts are of no use and None).  theta goes down if there are too many for the card; `spare`
        bytes stay free"""
        t, dev, p = self.torch, self.dev, lambda a: ctypes.c_void_p(a.data_ptr()) if a is not None else ctypes.c_void_p(None)   # noqa: E731
        assert self.nv < 1 << 29, 'the numbers of the vertices have 29 bits in a shortlist: SHORT=0'
        lib, z, st = short_library(), ctypes.c_void_p(None), FL.Step(0, 0, 0, 0, 0)
        if self.slices is None and self.nv > 1.5e8:          # keys and blocks with the pieces: 12 bytes a vertex of the card are worth more here
            self.detach()
            self.slices = True
        up, S, seen = t.zeros(self.nv, dtype=t.float32, device=dev), Short(self), 0
        cuts, hist, top = t.tensor(self.CUTS, dtype=t.float32, device=dev), None if move else t.zeros(len(self.CUTS), dtype=t.int64, device=dev), []
        for q, rows, c, d in self.through():
            v, w, e0, e1, _ = q
            assert self.lib.rows_sweep(FL.GROW, ctypes.byref(rows), ctypes.byref(st), p(h), p(P), p(G), z, z, z, p(up), z, z, z) == 0
            if rest is not None:
                up[v:w] *= rest[v:w]
            if move:
                h[v:w] += up[v:w]
            if not seen:                                     # the first piece is on the card: what may the shortlist take?
                t.cuda.empty_cache()
                room = (t.cuda.mem_get_info(dev)[0] - spare - 7e8) / 8.1
            also = self.also[e0:e1].to(dev, non_blocking=True) if self.also is not None else None
            nt = (len(d) + FL.TILE - 1) // FL.TILE
            words, tiles, tops = t.zeros((len(d) + 31) // 32, dtype=t.int32, device=dev), t.zeros(nt, dtype=t.int32, device=dev), t.full((nt,), -1e30, dtype=t.float32, device=dev)
            share = (room - S.n) * len(d) / (self.N - e0)
            for i in range(60):
                how = Near(theta, p(None if move else up), p(also), z, p(cuts), len(self.CUTS))
                assert lib.short_mark(ctypes.byref(rows), ctypes.byref(how), ctypes.c_float(STAYS * theta), p(rest), p(h), p(P), p(G), p(words), p(tiles), p(None if i else hist), p(tops)) == 0
                at = t.cumsum(tiles, 0, dtype=t.int64)
                m = int(at[-1])
                if m <= share:
                    break
                theta *= 0.8
            else:
                raise MemoryError(f'the first rows of the vertices and those that stay in do not fit on the card: {m} of a piece, room for {share:.0f}')
            if not move:
                top.append(tops.max())
            dst, x, vt = t.empty(m, dtype=t.int32, device=dev), t.empty(m, dtype=t.float32, device=dev), t.empty((m + FL.TILE - 1) // FL.TILE, dtype=t.int32, device=dev)
            at -= tiles
            assert lib.short_take(ctypes.byref(rows), p(also), p(h), p(P), p(G), p(words), p(at), p(dst), p(x), p(vt)) == 0
            S.add(q, dst, x, vt, words.cpu())
            seen = e1
        S.theta = theta
        return up, S, None if move else (float(t.stack(top).max()), hist.tolist())

    def listed(self, h, P, G, theta):
        """(what h rises by, the rows with slack below theta as a Listed, largest residual and counts over all rows): trimmed by passes over all rows until there is room for the list, on the host (16 bytes a
        row) and later on the card; theta goes down if that takes too long"""
        t, dev, p, z = self.torch, self.dev, lambda a: ctypes.c_void_p(a.data_ptr() if a is not None else None), ctypes.c_void_p(None)      # noqa: E731
        S, up, alive, left, i = Listed(self), t.zeros(self.nv, dtype=t.float32, device=dev), t.ones(self.nv, dtype=t.bool, device=dev), self.nv, 0
        hist, cuts, tops = t.zeros(len(self.CUTS), dtype=t.int64, device=dev), t.tensor(self.CUTS, dtype=t.float32, device=dev), []
        st = FL.Step(0, 0, 0, 0, 0)
        while True:
            out, inn, n = t.zeros_like(alive), t.zeros_like(alive), 0
            for q, rows, c, d in self.through():
                nt = (len(d) + FL.TILE - 1) // FL.TILE
                tiles = t.zeros(nt, dtype=t.int32, device=dev)
                if i == 0:                                   # the rises, and the numbers over all rows
                    assert self.lib.rows_sweep(FL.GROW, ctypes.byref(rows), ctypes.byref(st), p(h), p(P), p(G), z, z, z, p(up), z, z, z) == 0
                    top = t.full((nt,), -1e30, dtype=t.float32, device=dev)
                    how = Near(-1e9, p(None), p(None), p(alive), p(cuts), len(self.CUTS))
                    assert near_library().near_pass(ctypes.byref(rows), ctypes.byref(how), p(h), p(P), p(G), p(out), p(inn), p(tiles), p(hist), p(top)) == 0
                    tops.append(top.max())
                also = self.also[q[2]:q[3]].to(dev, non_blocking=True) if self.also is not None else None
                how = Near(theta, p(up), p(also), p(alive), z, 0)
                assert S.lib.list_near(ctypes.byref(rows), ctypes.byref(how), ctypes.c_float(STAYS), p(h), p(P), p(G), p(out), p(inn), p(tiles)) == 0
                n += int(tiles.sum())
                del also, tiles
            i += 1
            alive &= out & inn
            was, left = left, FL.count(alive)
            if n <= self.room_for_lists():
                break
            if i % 6 == 0 or left > 0.98 * was:
                theta *= min(0.95, max(0.7, 0.97 * self.room_for_lists() / n))      # as if their number went with theta (0.7 at once left 565 M rows on 1.3e10, with room for 970 M)
        del out, inn
        for q, rows, c, d in self.through():
            also, tiles = self.also[q[2]:q[3]].to(dev, non_blocking=True) if self.also is not None else None, t.zeros((len(d) + FL.TILE - 1) // FL.TILE, dtype=t.int32, device=dev)
            how, mark = Near(theta, p(up), p(also), p(alive), z, 0), [t.zeros_like(alive) for _ in range(2)]
            assert S.lib.list_near(ctypes.byref(rows), ctypes.byref(how), ctypes.c_float(STAYS), p(h), p(P), p(G), *map(p, mark), p(tiles)) == 0
            at = t.cumsum(tiles, 0, dtype=t.int64)
            k, x, y, sl = (t.empty(int(at[-1]), dtype=a, device=dev) for a in (t.int32, t.int32, t.int32, t.float32))
            at -= tiles
            assert S.lib.list_take(ctypes.byref(rows), ctypes.byref(how), ctypes.c_float(STAYS), p(h), p(P), p(G), p(at), p(k), p(x), p(y), p(sl)) == 0
            S.parts.append((q[2], *(a.cpu() for a in (k, x, y, sl))))
            S.n += len(k)
            del k, x, y, sl, at, tiles, mark, also
        S.theta, S.passes = theta, i + 1
        return up, S, (float(t.stack(tops).max()), hist.tolist())

    def settled(self, h, P, G, rest, drop, sweeps, tol=1e-6, theta=0.1):
        """Full.settle for the vertices `rest` by shortlists, until a pass over all rows finds no rise: (sweeps, passes, largest rise, vertices still rising, largest residual, counts), all of them by that last pass"""
        h -= drop * rest
        n, i = 0, 0
        while True:
            up, S, said = self.shortlist(h, P, G, theta, rest, move=False)
            big, i = float(up.max()), i + 1
            if S.theta < float(E.get('WIDE', '0.04')) and i == 1 and big >= tol:      # no room for them
                h += up
                del up, S
                n = 1 + self.settle(None, h, P, G, 0.0, sweeps - 1, tol, rest)[0]
                continue
            if big < tol or n >= sweeps:                     # a violated cycle would lift h for ever
                break
            h += up
            n += 1 + S.settle(h, sweeps - n - 1, rest, tol)[0]
            del S
        return n, i, big, FL.count(up > tol), *said

    def choose(self, h, P, G, theta, rest, drop, sweeps, both, fits, tol=1e-6):
        """settle(rest), settle(all) and near_core() with trim() by shortlists: a few passes over all rows instead of 40 to 60.  fits(rows, vertices): what they take of the card, 1 is all of it.
        Returns the largest residual and the counts over all rows, theta, and the rows (places, sources, targets), trimmed to the end"""
        t, dev = self.torch, self.dev
        h -= drop * rest
        n = [0, 0]
        stall = int(E.get('STALL', '4'))
        wide = float(E.get('WIDE', '0.04'))                  # a shortlist that must stop at a smaller slack than this has no room on the card: then every sweep is a pass over all rows
        up, S, _ = self.shortlist(h, P, G, 0.1, rest)
        passes = 1
        if S.theta >= wide:
            n[0], big = S.settle(h, sweeps - 1, rest, tol)
            del up, S
        else:
            del up, S
            n[0] = self.settle(None, h, P, G, 0.0, sweeps - 1, tol, rest)[0] + 1
            passes = n[0]
        spare = 4 * self.nv                                  # masks of vertices, or what h rises by
        up, S, _ = self.shortlist(h, P, G, 0.1, move=False, spare=spare)
        passes += 1
        h += up
        if S.theta >= wide:
            n[1], big = S.settle(h, both - 1, None, tol, stall)
        for i in range(4):
            if S.theta < wide:
                break
            del up, S
            up, S, said = self.shortlist(h, P, G, theta + 1.5 * big, None, move=False, spare=spare)
            passes += 1
            was, big = big, float(up.max())
            if i == 3 or (S.theta >= wide and big <= max(tol, 2 * was)):      # nothing outside the shortlist rises faster than what was left inside it
                break
            h += up
            if S.theta >= wide:
                k, big = S.settle(h, both, None, tol, stall)
                n[1] += k
        how = 'shortlists'
        if S.theta < wide:                                   # and only the rows that count go on the card
            del up, S
            k, big, _ = self.settle(None, h, P, G, 0.0, both, tol, t.ones(self.nv, dtype=t.bool, device=dev), stall)
            up, S, said = self.listed(h, P, G, theta + big)
            n[1], how, passes, big = n[1] + k + 1, 'all rows', passes + k + S.passes, float(up.max())
        theta = min(S.theta, theta + big)                    # the worst cycle gains `big` a step, one that gains less is violated too: its rows are up to `big` behind the worst row of their vertex
        say(f'  settled in {n[0]} and {n[1]} sweeps over {how}, {passes} passes over all rows (last rise {big:.1e}, {FL.count(up > tol)} vertices still rising); {S.n} rows on the card, slack < {theta:.4g}')
        P.set_(), G.set_()                                   # their memory is free although the caller still has the names
        self.detach()
        pt_h = h.cpu().numpy()
        if isinstance(S, Listed):                            # h and up are in its slacks
            h.set_()
            h = up = None
            t.cuda.empty_cache()
            S.upload()
        t.cuda.empty_cache()
        theta, alive = self.fitted(S, h, up, theta, fits)
        return *said, theta, pt_h, *S.take(h, theta, up, alive)

    def fitted(self, S, h, up, theta, fits):
        """the largest slack, theta at most, at which what is left of the rows of a Short or Listed fits on the card, and the vertices between which they lie"""
        t, dev = self.torch, self.dev
        alive = t.ones(self.nv, dtype=t.bool, device=dev)
        rows, nv, i = S.core(h, theta, up, alive)
        say(f'  slack < {theta:.4f}: {rows} rows on {nv} vertices after trimming ({i} rounds), {fits(rows, nv):.2f} of the card')
        if fits(rows, nv) > 1:                               # the largest theta that fits, to 3 % of the card
            lo, hi, best, wide = 0.0, theta, None, alive
            for _ in range(14):
                x = (lo + hi) / 2
                alive = wide.clone()                         # what a smaller theta leaves lies in what the larger one left
                rows, nv, i = S.core(h, x, up, alive)
                full = fits(rows, nv)
                say(f'  slack < {x:.4f}: {rows} rows on {nv} vertices after trimming ({i} rounds), {full:.2f} of the card')
                if full <= 1:
                    lo, best = x, alive
                    if full > 0.97:
                        break
                else:
                    hi, wide = x, alive
            if best is None:
                raise MemoryError('the rows that stay in do not fit on the card')
            theta, alive = lo, best
            del wide, best
        return theta, alive

    # ---- the same with 10 bytes of the card for a vertex instead of 19 (csrc/marked_lists.cu, slim_pass): from 1.5e8 vertices on
    def slim(self):
        return getattr(self, 'cramped', False) or {'0': False, '1': True}.get(E.get('SLIM', ''), self.nv > 1.5e8)      # cramped: shortlists had no room before

    def fixed(self, pt, room=64.0):
        """h as 32-bit numbers and their unit, P, G; room: |h| stays below it"""
        t, n = self.torch, 1 << 26
        self.detach()
        self.slices = True
        unit = 2.0 ** (math.ceil(math.log2(max(room, 4 * float(np.abs(pt.h).max())))) - 31)      # h may rise by as much as three times its size
        H = t.empty(self.nv, dtype=t.int32, device=self.dev)
        for a in range(0, self.nv, n):
            H[a:a + n] = (t.as_tensor(pt.h[a:a + n], device=self.dev) / unit).round_().int()
        return (H, unit, *self.dense(pt, False)[1:])

    def slim_pass(self, mode, point, rows, how, *arrays):
        H, unit, P, G = point
        p, d = lambda a: a if isinstance(a, ctypes.c_void_p) else ctypes.c_void_p(a.data_ptr() if a is not None else None), ctypes.c_double      # noqa: E731
        flags = () if rows.first is None else (rows.first,)
        assert list_library(bool(flags)).slim_pass(mode, ctypes.byref(rows), ctypes.byref(how), ctypes.c_float(STAYS), p(H), d(unit), p(P), p(G), *map(p, arrays + flags)) == 0

    def slim_rises(self, point, count=False):
        """a pass over all rows: (piece, what h rises by at its vertices) one after the other; count: a list that gets the largest residual and the counts over all rows at the end"""
        t, dev, none = self.torch, self.dev, ctypes.c_void_p(None)
        cuts, hist, tops = t.tensor(self.CUTS, dtype=t.float32, device=dev), t.zeros(len(self.CUTS), dtype=t.int64, device=dev), []
        for q, rows, c, d in self.through(self.wide):
            up, top = t.zeros(q[1] - q[0], dtype=t.float32, device=dev), t.full(((len(d) + FL.TILE - 1) // FL.TILE,), -1e30, dtype=t.float32, device=dev) if count is not False else None
            how = Near(0, none, none, none, ctypes.c_void_p(cuts.data_ptr()), len(self.CUTS) if count is not False else 0)
            self.slim_pass(0, point, rows, how, ctypes.c_void_p(up.data_ptr() - 4 * q[0]), none, none, none, hist if count is not False else none, top)
            if top is not None:
                tops.append(top.max())
            yield q, rows, d, up
        if count is not False:
            count += [float(t.stack(tops).max()), hist.tolist()]

    def slim_settle(self, point, sweeps, tol=1e-6, rest=None, stall=0):
        """Full.settle; rest: a mask on the host.  With stall all vertices rise at once (Short.settle), otherwise piece after piece"""
        t, H, was = self.torch, point[0], []
        for i in range(sweeps):
            tops, wait = [], []
            for (v, w, *_), _, _, up in self.slim_rises(point):
                if rest is not None:
                    up *= t.as_tensor(rest[v:w], device=self.dev)
                tops.append(up.max())
                up = (up / point[1]).round_().int()
                if stall:
                    wait.append((v, w, up.cpu()))
                else:
                    H[v:w] += up
            for v, w, up in wait:
                H[v:w] += up.to(self.dev)
            was.append(float(t.stack(tops).max()))
            if was[-1] < tol or (stall and i >= stall and was[-1] > 0.5 * was[-1 - stall]):
                break
        return len(was), was[-1] if was else 0.0

    most_listed = None

    def room_for_lists(self):
        """how many rows can be listed on the card beside the masks of the trimming: 12.2 bytes a row, 7 a vertex"""
        card = self.torch.cuda.get_device_properties(self.dev).total_memory
        return self.most_listed or min((0.97 * card - 7 * self.nv - 1e9) / 12.2, 1.1e9 * max(1.0, card / 17e9))

    def slim_gain(self, point, k=20, most=10):
        """Full.gain by slim passes: one copy of h on the card, the one to compare with on the host.  h is changed"""
        H, unit, best = point[0], point[1], None
        for _ in range(most):
            was = H.cpu()
            if self.slim_settle(point, k, 1e-6, None, k)[1] < 1e-6:      # all vertices rise at once, as in Full.gain
                return 0.0
            rate = max(int((H[a:a + (1 << 26)] - was[a:a + (1 << 26)].to(self.dev)).max()) for a in range(0, self.nv, 1 << 26)) * unit / k
            if best is not None and rate > 0.97 * best:
                return min(rate, best)
            best = rate
        return best

    def slim_listed(self, point, theta, tol=1e-6):
        """Full.listed: (the rows, largest residual and counts over all rows, largest rise, vertices still rising)"""
        t, dev, none = self.torch, self.dev, ctypes.c_void_p(None)
        S, U, alive, left, i, said, rise = Listed(self, self.wide), t.empty(self.nv, dtype=t.float32), t.ones(self.nv, dtype=t.bool, device=dev), self.nv, 0, [], [0.0, 0]
        at = lambda a, v: ctypes.c_void_p(a.data_ptr() - a.element_size() * v)      # noqa: E731
        near = lambda q: Near(theta, none, ctypes.c_void_p(also.data_ptr()) if also is not None else none, ctypes.c_void_p(alive.data_ptr()), none, 0)      # noqa: E731
        while True:
            inn, n = t.zeros_like(alive), 0
            for q, rows, c, d, *up in ((q, rows, None, d, up) for q, rows, d, up in self.slim_rises(point, said)) if i == 0 else self.through(self.wide):
                v, w, e0, e1, _ = q
                if i == 0:
                    U[v:w] = up[0].cpu()
                    rise = [max(rise[0], float(up[0].max())), rise[1] + int((up[0] > tol).sum())]
                up = up[0] if i == 0 else U[v:w].to(dev)
                also = self.also[e0:e1].to(dev, non_blocking=True) if self.also is not None else None
                out, tiles = t.zeros(w - v, dtype=t.bool, device=dev), t.zeros((len(d) + FL.TILE - 1) // FL.TILE, dtype=t.int32, device=dev)
                self.slim_pass(1, point, rows, near(q), at(up, v), at(out, v), inn, tiles, none, none)
                alive[v:w] &= out                            # the pieces after this one see it already
                n += int(tiles.sum())
            i += 1
            alive &= inn
            was, left = left, FL.count(alive)
            if n <= self.room_for_lists():
                break
            if i % 6 == 0 or left > 0.98 * was:
                theta *= min(0.95, max(0.7, 0.97 * self.room_for_lists() / n))      # as if their number went with theta (0.7 at once left 565 M rows on 1.3e10, with room for 970 M)
        H, unit, P, G = point
        p = lambda a: ctypes.c_void_p(a.data_ptr())          # noqa: E731
        for q, rows, c, d in self.through(self.wide):
            v, w, e0, e1, _ = q
            up, also = U[v:w].to(dev), self.also[e0:e1].to(dev, non_blocking=True) if self.also is not None else None
            out, tiles = t.zeros(w - v, dtype=t.bool, device=dev), t.zeros((len(d) + FL.TILE - 1) // FL.TILE, dtype=t.int32, device=dev)
            self.slim_pass(1, point, rows, near(q), at(up, v), at(out, v), inn, tiles, none, none)
            pos = t.cumsum(tiles, 0, dtype=t.int64)
            k, x, y, sl = (t.empty(int(pos[-1]), dtype=a, device=dev) for a in (t.int32, t.int32, t.int32, t.float32))
            pos -= tiles
            how = near(q)
            assert S.lib.slim_take(ctypes.byref(rows), ctypes.byref(how), ctypes.c_float(STAYS), p(H), ctypes.c_double(unit), p(P), p(G), at(up, v), p(pos), p(k), p(x), p(y), p(sl), *([p(rows.first)] if self.wide else [])) == 0
            S.parts.append((e0, *(a.cpu() for a in (k, x, y, sl))))
            S.n += len(k)
        S.theta, S.passes = theta, i + 1
        return S, said, rise

    def slim_done(self, point):
        """h of a point as doubles on the host; its memory on the card is free"""
        h = point[0].cpu().numpy() * point[1]
        for a in (point[0], *point[2:]):
            a.set_()
        self.detach()
        self.torch.cuda.empty_cache()
        return h

    def slim_choose(self, pt, theta, rest, drop, sweeps, both, fits, tol=1e-6):
        """Full.choose; rest: a mask on the host"""
        point = self.fixed(pt)
        for v, w, *_ in self.pieces:
            point[0][v:w] -= round(drop / point[1]) * self.torch.as_tensor(rest[v:w], device=self.dev)
        n0, _ = self.slim_settle(point, sweeps, tol, rest)
        held = point[0].cpu() if E.get('HOLD', '1') == '1' else None      # h rises at all vertices to find the rows of the worst cycles; the stretch begins before that (417 M rows, 2100 iterations: 0 rows violated by more than 0.01, not 77 549)
        n1, big = self.slim_settle(point, both, tol, None, int(E.get('STALL', '4')))
        S, said, (big, left) = self.slim_listed(point, theta + big)
        theta = S.theta
        say(f'  settled in {n0} and {n1} sweeps, {n0 + n1 + S.passes} passes over all rows (last rise {big:.1e}, {left} vertices still rising); {S.n} rows with slack < {theta:.4g}')
        unit, h = point[1], self.slim_done(point)
        if held is not None:
            h = held.numpy() * unit
        del point, held
        S.upload()
        theta, alive = self.fitted(S, None, None, theta, fits)
        return *said, theta, h, *S.take(None, theta, None, alive)

    def slim_settled(self, pt, rest, drop, sweeps, tol=1e-6):
        """Full.settled: (h, sweeps, largest rise, vertices still rising, largest residual, counts)"""
        point, said, big, left = self.fixed(pt), [], 0.0, 0
        for v, w, *_ in self.pieces:
            point[0][v:w] -= round(drop / point[1]) * self.torch.as_tensor(rest[v:w], device=self.dev)
        n, _ = self.slim_settle(point, sweeps, tol, rest)
        for (v, w, *_), _, _, up in self.slim_rises(point, said):
            up *= self.torch.as_tensor(rest[v:w], device=self.dev)
            big, left = max(big, float(up.max())), left + FL.count(up > tol)
        return self.slim_done(point), n, big, left, *said

    def settle(self, pt, h, P, G, drop, sweeps, tol=1e-6, rest=None, stall=0):
        """step 1; rest: the vertices that may move, if not all outside the last working set.  The others must not: when all moved, violated cycles raised h unevenly and the rows with multipliers
        had slack, so they left the working set (2026-12-28).  stall: end as soon as the largest rise has not halved in that many sweeps; what is left then is the gain of a cycle, and every further sweep
        only lifts the vertices behind it by that much once more"""
        t = self.torch
        was = []
        rest = ~t.as_tensor(pt.core, device=self.dev) if rest is None else rest
        h -= drop * rest
        for i in range(sweeps):
            up = t.zeros(self.nv, dtype=t.float32, device=self.dev)
            self.sweep(FL.GROW, h, P, G, up)
            up *= rest
            h += up
            big = float(up.max())
            was.append(big)
            if big < tol or (stall and i >= stall and big > 0.5 * was[-1 - stall]):
                break
        return i + 1, big, FL.count(up > tol)

    def gain(self, h, P, G, k=20, most=10):
        """An upper bound for the largest gain a step on a cycle, whatever h: the largest rise of k sweeps, divided by k.  The first sweeps repair what h lags behind, so blocks of k
        sweeps go on until the bound no longer falls by a thirtieth.  h is changed.  A cycle that gains g a step makes h rise by at least g a sweep on it for ever."""
        t, best = self.torch, None
        for i in range(most):
            h0 = h.clone()
            for j in range(k):
                up = t.zeros(self.nv, dtype=t.float32, device=self.dev)
                self.sweep(FL.GROW, h, P, G, up)
                h += up
                if float(up.max()) < 1e-6:
                    return 0.0
            rate = float((h - h0).max()) / k
            if best is not None and rate > 0.97 * best:
                return min(rate, best)
            best = rate
        return best

    tight = 0.0                                              # share of the working set for nearly tight cycles (env TIGHT)
    detour = False                                           # choose the rows by their detours (search/marked_rowgen.py, DETOUR=1)
    also = None                                              # a mark for each row (host, a tensor of bytes or Marks): 1 in an earlier working set, 2 with a multiplier; these count as near whatever their slack, but see Short (search/marked_rowgen.py)

    CUTS = (-1e-2, -1e-3, -1e-4, -1e-5, 0, 1e-4, 1e-3, 3e-3, 0.01, 0.02, 0.05, 0.1)

    def near(self, h, P, G, theta, cap, fresh=None):
        """step 2: (largest violation, rows with slack < every cut, the rows with slack < theta as arrays e, source, target, slack on the host); theta goes down if more than cap rows are nearer.
        fresh = (vertices, lift): rows that touch one of these vertices count as if their slack were less by `lift`"""
        t = self.torch
        if fresh is None:
            m, said, _ = self.pick(h, P, G, theta, count=True)
            if m <= cap or cap == 0:                         # cap 0: only the numbers are asked for
                got = self.pick(h, P, G, theta, take=True)[2] if cap else []
                e = np.concatenate([x[0].numpy().astype(np.int64) + x[4] for x in got]) if got else np.zeros(0, dtype=np.int64)
                return *said, e, *(np.concatenate([x[j].numpy() for x in got]) if got else np.zeros(0, dtype=z) for j, z in ((1, np.int32), (2, np.int32), (3, np.float32)))
        n, top, got = t.zeros(len(self.CUTS), dtype=t.int64, device=self.dev), [-1e9], []
        first = t.as_tensor(self.first[:-1], device='cpu')
        fine = t.tensor(np.concatenate([[theta], theta - np.geomspace(1e-4, 8, 400)]), dtype=t.float32, device=self.dev).flip(0)      # slacks, rising
        hist = t.zeros(len(fine), dtype=t.int64, device=self.dev)

        def lifted(q, r, d):
            if fresh is not None:
                r += fresh[1] * (fresh[0][t.cumsum(d < 0, 0, dtype=t.int32) - 1 + q[0]] | fresh[0][d & 0x7FFFFFFF])

        def look(q, r, c, d):
            lifted(q, r, d)
            if self.also is not None:
                r[self.also[q[2]:q[3]].to(self.dev) > 0] = 1e3
            hist.add_(t.bincount(t.bucketize(-r[r > -theta], fine), minlength=len(fine))[:len(fine)])
        self.sweep(FL.RESID, h, P, G, each=look)
        below = hist.cumsum(0)                               # rows with slack at most fine[i]
        if int(below[-1]) > cap:                             # collecting more would not fit (2026-12-27: 187 GB were not enough on all windows from a bad start)
            i = int((below <= cap).sum()) - 1
            theta = float(fine[max(i, 0)])
            say(f'  {int(below[-1])} rows are near; only those with slack < {theta:.4g} are taken')

        def each(q, r, c, d):
            v, w, e0, e1, _ = q
            lifted(q, r, d)
            top[0] = max(top[0], float(r.max()))
            for i, x in enumerate(self.CUTS):
                n[i] += (r > -x).sum()
            if self.also is not None:
                r[self.also[q[2]:q[3]].to(self.dev) > 0] = 1e3
            e = (r > -theta).nonzero().ravel()
            s = t.searchsorted(first[v:w].to(self.dev) - e0, e, right=True) - 1 + v
            got.append([a.cpu().numpy() for a in (e + e0, s.int(), d[e] & 0x7FFFFFFF, -r[e])])
        self.sweep(FL.RESID, h, P, G, each=each)
        e, s, d, sl = (np.concatenate([g[i] for g in got]) for i in range(4))
        return top[0], n.tolist(), e, s, d, sl

    def detours(self, s, d, sl, core, sweeps=100):
        """for rows s -> d of slack sl: the slack of the cheapest way from the vertices `core` through the row back to one of them (2026-12-30).  h outside the working set is settled before every look, so a row
        left out can be violated only if phi, u and Theta take away the slack of the whole way; its own slack says less: ways of many rows that are near one by one are not near"""
        t, dev, step = self.torch, self.dev, 1 << 25
        t.cuda.empty_cache()
        most = int((t.cuda.mem_get_info(dev)[0] - 12 * self.nv - 2e9) / 12)      # 12 bytes a row and 12 a vertex on the card
        if len(s) > most:                                    # the rows with the least slack, the others count as far
            k = sl < np.quantile(sl[::max(1, len(sl) // 10 ** 6)], 0.98 * most / len(sl))
            say(f'  {len(s)} rows are too many for the card at once: the detours of the {int(k.sum())} nearest')
            out = np.full(len(s), 1e3, dtype=np.float32)
            out[k] = self.detours(s[k], d[k], sl[k], core, sweeps)
            return out
        x, y, w = t.as_tensor(s, device=dev), t.as_tensor(d, device=dev), t.as_tensor(sl, device=dev).clamp_(min=0)
        far = []
        for a, b in ((x, y), (y, x)):
            f, last = t.full((self.nv,), 1e3, dtype=t.float32, device=dev), None
            f[core] = 0
            for i in range(sweeps):                          # in place: each part sees what the ones before it have found
                for j in range(0, len(w), step):
                    f.scatter_reduce_(0, b[j:j + step].long(), w[j:j + step] + f[a[j:j + step]], 'amin')
                now = float(f.sum(dtype=t.float64))          # it only falls
                if last is not None and last - now <= 1e-3:
                    break
                last = now
            far.append(f)
        for j in range(0, len(w), step):
            w[j:j + step] += far[0][x[j:j + step]] + far[1][y[j:j + step]]
        out = w.cpu().numpy()
        del x, y, w, far, f
        t.cuda.empty_cache()
        return out

    def tight_core(self, s, d, sl, core, most):
        """core and the vertices on cycles of nearly tight rows, wherever they are: what is left when rows of slack at most x between vertices without such a row in and out are taken away, for the largest x
        that leaves at most `most` rows.  A cycle far from the core costs little by itself, so a small move of the tables can make it gain, but its detour from the core is long: on the 4.9e9 rows of
        unit 302, detours from the multipliers alone left 1.6 M rows violated by 0.01 after 3000 iterations, slack alone 0.3 M from a worse start (2026-12-30)"""
        t = self.torch
        for x in (3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 1e-6):
            k = np.flatnonzero(sl <= x)
            if not len(k):
                break
            at, nv, _ = self.trim(s[k], d[k])
            if len(at) <= most:
                k = k[at]
                say(f'  tight cycles: {len(k)} rows of slack at most {x:g} between {nv} vertices, core before {len(core)}')
                on = t.zeros(self.nv, dtype=t.bool, device=self.dev)
                on[core] = True
                for a in range(0, len(k), 1 << 26):
                    on[t.as_tensor(s[k[a:a + (1 << 26)]], device=self.dev).long()] = True
                return on.nonzero().ravel()
        return core

    def near_core(self, point, theta, cap, room=8e8, core=None, tight=0):
        """near() after trim(), for graphs of which the nearly tight rows are too many for the card (4.47e9 rows at a start: 1.1e9 had slack < 0.1, 0.06e9 of them after trimming).  Vertices without such
        a row in and one out go in passes over all rows until at most `room` are left; these go to the host (20 bytes each), h and the rest of the point leave the card, and trimming ends there on sources and
        targets alone.  point: the list [h, P, G] or [h, P, G, up], which is emptied.  cap: at most that many rows come back, with a smaller theta.
        tight: with a core, up to that many rows on nearly tight cycles are put into it first (env TIGHT, the share of what the card holds).
        core: vertices (on the card); the rows are then chosen by their detours, not by their slack (env DETOUR=1).
        up: what h rises by at every vertex in the next sweep; slack is then counted from the vertex's worst row.  Where violated cycles make a region rise for ever all its rows are violated, and the
        most violated ones do not hang together (372 M of them, 71 M after trimming); the worst rows of every vertex are what the cycles consist of (as in policy iteration)"""
        t, dev = self.torch, self.dev
        h, P, G, up = (point + [None])[:4]
        cap0 = cap
        if core is not None:                                 # the rows are chosen by their detours, at the end
            cap = room
            if up is not None and float(up.max()) > 1e-6:    # cycles that still rise are near whatever lies between
                core = t.unique(t.cat([core, (up > 0.5 * up.max()).nonzero().ravel()]))
        alive, i, left, collect = t.ones(self.nv, dtype=t.bool, device=dev), 0, self.nv, False
        while True:
            out, inn = t.zeros_like(alive), t.zeros_like(alive)
            cnt, said, got = self.pick(h, P, G, theta, up, alive, (out, inn), count=i == 0, take=collect)
            if i == 0:
                top, n = said
            i += 1
            if collect:
                break
            alive &= out & inn
            m, left = left, FL.count(alive)
            if cnt <= room:
                collect = True
            elif left > 0.98 * m or i % 12 == 0:
                theta *= 0.7
        del h, P, G, up
        point.clear()
        self.detach()
        rounds = 0
        say(f'  {i} passes: slack < {theta:.4g}: {sum(len(x[0]) for x in got)} rows between {left} vertices')
        card = [[x[1].to(dev), x[2].to(dev)] for x in got]
        while True:                                          # the end of the trimming: sources and targets on the card
            out.zero_(), inn.zero_()
            for x in card:
                k = alive[x[0]] & alive[x[1]]
                if int(k.sum()) < 0.9 * len(k):
                    x[:] = [y[k] for y in x]
                    k = slice(None)
                out[x[0][k]], inn[x[1][k]] = True, True
            alive &= out & inn
            m, left, rounds = left, FL.count(alive), rounds + 1
            if m - left <= 1e-4 * left:                      # the rest is left to trim()
                break
        del card, x, k, out, inn
        t.cuda.empty_cache()
        keep = [(alive[x[1].to(dev)] & alive[x[2].to(dev)]).cpu() for x in got]
        most = sum(int(k.sum()) for k in keep)
        say(f'  {rounds} rounds: {most} rows between {left} vertices')
        if most > cap:                                       # those with the least slack
            j = max(1, most // 10 ** 6)
            some = np.concatenate([x[3][::j][k[::j]].numpy() for x, k in zip(got, keep)])
            theta = float(np.quantile(some, 0.98 * cap / most))
            keep = [k & (x[3] < theta) for x, k in zip(got, keep)]
        for x, k in zip(got, keep):
            k = k.nonzero().ravel()
            x[:4] = [y[k] for y in x[:4]]
        del alive, keep
        say(f'  slack < {theta:.4g}: {sum(len(x[0]) for x in got)} rows')
        e, s, d, sl = np.concatenate([x[0].numpy().astype(np.int64) + x[4] for x in got]), *(np.concatenate([x[j].numpy() for x in got]) for j in (1, 2, 3))
        got.clear()
        t.cuda.empty_cache()
        if core is not None:
            if tight:
                core = self.tight_core(s, d, sl, core, tight)
            sl = self.detours(s, d, sl, core)
            if len(e) > cap0:
                k = sl < np.quantile(sl[::max(1, len(sl) // 10 ** 6)], 0.98 * cap0 / len(sl))
                e, s, d, sl = e[k], s[k], d[k], sl[k]
            say(f'  detour < {float(sl.max()) if len(sl) else 0:.4g}: {len(e)} rows')
        return top, n, e, s, d, sl

    def trim(self, s, d, piece=1 << 26):
        """step 3: which rows lie between vertices with a row in and a row out.  By pieces: indices and counts take 8 bytes a row while they are made, which 565 M rows at once
        did not leave room for on the 16 GB card (2026-12-28)"""
        t = self.torch
        part = [[a, *(t.as_tensor(x[a:a + piece], device=self.dev) for x in (s, d)), None] for a in range(0, len(s), piece)]
        good = t.zeros(self.nv, dtype=t.bool, device=self.dev)
        for i in range(2000):
            out, inn = t.zeros_like(good), t.zeros_like(good)
            for x in part:
                out[x[1].long()], inn[x[2].long()] = True, True
            good, lost = out & inn, 0
            for x in part:
                k = good[x[1].long()] & good[x[2].long()]
                n = int(k.sum())
                if n < len(k):
                    lost += len(k) - n
                    k = k.nonzero().ravel()
                    x[1:] = [x[1][k], x[2][k], k.int() if x[3] is None else x[3][k]]
            if not lost:
                break
        at = [x[0] + (np.arange(len(x[1])) if x[3] is None else x[3].cpu().numpy().astype(np.int64)) for x in part]
        return np.concatenate(at) if at else np.arange(0), int(good.sum()), i


def start(F, T, pt, spec):
    """the first point: period 2 in the sea, and where solved points of smaller sets have a value, their mean"""
    K = len(T['tab'])

    class Seed:                                              # what marked_lp.from_period_two asks of an operator
        nh, o_h, o_p, o_u, o_theta = F.nv, 1, 1 + F.nv, 1 + F.nv + 64 * K, NB
        nv, ed, full, cosets = 1 + F.nv + 64 * K + NB, dict(key=F.key, blk=F.blk), (np.arange(64 * K),), np.arange(NB)
        viol = staticmethod(lambda y: (0.0, 0.0))
    y = ML.from_period_two(Seed, T, E['SEA_CERT'], E['SEA_TABLE'])
    pt.h, pt.phi, pt.u = y[1:Seed.o_p].copy(), y[Seed.o_p:Seed.o_u].copy(), y[Seed.o_u:].copy()
    del y
    pts = [] if spec == 'P2' else [s.split(':') for s in spec.split()]
    acc = {f: [np.zeros(len(getattr(pt, f))), np.zeros(len(getattr(pt, f)), dtype=np.int8)] for f in ('h', 'phi', 'u', 'theta')}
    ms = []

    def add(f, at, x):
        acc[f][0][at] += x
        acc[f][1][at] += 1
    for path, graph in pts:
        Z = np.load(path)
        tab = np.fromfile(graph + '.tab', dtype=np.int32, offset=4)
        assert np.array_equal(tab, T['tab'].ravel()), 'another table'
        key = Z['key']
        at = np.searchsorted(F.key, key)
        assert (F.key[np.minimum(at, F.nv - 1)] == key).all(), 'a vertex that the whole graph does not have'
        add('h', at, Z['h'])
        phi = Z['phi'].ravel()
        j = np.flatnonzero(phi)
        add('phi', j, phi[j])
        cos, im = Z['cosets'], ML.images(Z['cosets'])
        u = np.zeros(NB)
        u[cos] = u[im[1]] = Z['u']
        fv = Z['u'] - u[im].mean(axis=0)
        add('u', cos, fv)
        o = im[1] != cos
        add('u', im[1][o], fv[o])
        add('theta', Z['pairs'], Z['theta'])
        # multipliers by the row in the whole graph: the vertex and the byte of the letter
        e, mu = MG.multipliers(Z)
        deg = np.fromfile(graph + '.deg', dtype=np.uint16)
        src = np.searchsorted(np.cumsum(deg, dtype=np.int64), e, side='right')
        ms.append((at[src], np.asarray(np.memmap(graph + '.c', dtype=np.uint8, mode='r')[e]), mu))
        say(f'start: {path}: eta {float(Z["eta"]):.2e}, {len(key)} vertices, {len(e)} multipliers')
    for f, (s, n) in acc.items():
        x = getattr(pt, f)
        k = n > 0
        x[k] = s[k] / n[k]
    if ms:
        v, c, m = (np.concatenate([q[i] for q in ms]) for i in range(3))
        order = np.lexsort((c, v))
        v, c, m = v[order], c[order], m[order]
        new = np.concatenate([[True], (v[1:] != v[:-1]) | (c[1:] != c[:-1])])
        g = np.cumsum(new) - 1
        m = np.bincount(g, m) / len(pts)
        v, c = v[new], c[new]
        e = F.places(v, c)
        ok = e >= 0
        o = np.argsort(e[ok])
        pt.e, pt.mu = e[ok][o], m[ok][o].astype(np.float32)
        say(f'multipliers of {len(v)} rows, {int((~ok).sum())} of them not in the whole graph; mass {pt.mu.sum():.4f}')
    say(f'start: mean of {len(pts)} points; h on {int((acc["h"][1] > 0).sum())} vertices, phi on {int((acc["phi"][1] > 0).sum())} letters, f on {int((acc["u"][1] > 0).sum())} blocks')


def carried(F, state, graph):
    """a point on a smaller graph with the same table, on the whole one: h, working set and multipliers go by the vertex and the letter"""
    p, rd = Point.load(state), lambda e, dt: np.fromfile(f'{graph}.{e}', dtype=dt)   # noqa: E731
    key, deg = rd('key', np.uint64), rd('deg', np.uint16)
    at = np.searchsorted(F.key, key)
    assert (F.key[np.minimum(at, F.nv - 1)] == key).all(), 'a vertex that the whole graph does not have'
    h, core = np.zeros(F.nv), np.zeros(F.nv, dtype=bool)
    h[at], core[at] = p.h, p.core
    src = np.searchsorted(np.cumsum(deg, dtype=np.int64), p.e, side='right')
    e = F.places(at[src], rd('c', np.uint8)[p.e])
    assert (e >= 0).all()
    o = np.argsort(e)
    p.h, p.core, p.e, p.mu = h, core, e[o], p.mu[o]
    return p


def carry(pt, A, B):
    """the point on graph A (its vertices are all in B), on graph B"""
    out = Point.__new__(Point)
    out.__dict__.update(pt.__dict__)
    at = np.searchsorted(B.key, A.key)
    assert (B.key[np.minimum(at, B.nv - 1)] == A.key).all(), 'a vertex that the new graph does not have'
    out.h, out.core = np.zeros(B.nv), np.zeros(B.nv, dtype=bool)
    out.h[at], out.core[at] = pt.h, pt.core
    src = np.searchsorted(A.first, pt.e, side='right') - 1
    e = B.places(at[src], A.c.numpy()[pt.e])
    assert (e >= 0).all(), 'a row that the new graph does not have'
    o = np.argsort(e)
    out.e, out.mu = e[o], pt.mu[o]
    return out


def shrink(pt, A, B):
    """the same for a graph B whose vertices are all in A; multipliers of rows that B does not have go"""
    out = Point.__new__(Point)
    out.__dict__.update(pt.__dict__)
    at = np.searchsorted(A.key, B.key)
    assert (A.key[np.minimum(at, A.nv - 1)] == B.key).all()
    out.h, out.core = pt.h[at], pt.core[at]
    src = A.key[np.searchsorted(A.first, pt.e, side='right') - 1]
    v = np.minimum(np.searchsorted(B.key, src), B.nv - 1)
    k = np.flatnonzero(B.key[v] == src)
    e = B.places(v[k], A.c.numpy()[pt.e[k]])
    k, e = k[e >= 0], e[e >= 0]
    o = np.argsort(e)
    out.e, out.mu = e[o], pt.mu[k[o]]
    return out


class Stage:
    """A part of the windows (2026-12-27).  Solutions of different parts do not fit together (their mean gains 0.84 a step on some cycles), so the set grows.  The rows of blocks that do not survive
    the pruning of the part are left out; the blocks that the stage before did not have (`before`, a mask) are new: their rows count as near with slack < wide (0: like the others), and their unknowns may move by `far` (0: like the others).
    seen: the phi and Theta that some working set has read by now (dict of masks, kept up to date)."""
    LOW = -100.0

    def __init__(self, F, win, before, seen, wide=0.3, far=0.3):
        self.win, self.wide, self.far, self.seen, self.old = win, wide, far, seen, {f: a.copy() for f, a in seen.items()}
        self.ok, self.alive = F.prune(F.allowed(win))
        self.new = self.ok & ~before
        F.only(self.alive)

    def compact(self, F):
        """the rows of this stage as a graph of their own; from then on the stage belongs to that graph"""
        S = F.part(self.ok, self.alive)
        F.only(None)
        self.alive = F.torch.ones(S.nv, dtype=F.torch.bool)
        return S

    def dense(self, F, pt):
        h, P, G = F.dense(pt)
        G[:NB][~self.ok.to(F.dev)] = -1e6
        h[~self.alive.to(F.dev)] = self.LOW
        return h, P, G

    def rest(self, F, pt):
        return ~F.torch.as_tensor(pt.core, device=F.dev) & self.alive.to(F.dev)

    def enter(self, F, pt, sweeps):
        """h of the vertices outside the last working set from nothing: first by the old rows, then the others by all"""
        h, P, G = self.dense(F, pt)
        rest = self.rest(F, pt)
        if not pt.core.any():                                # no h to go on from: the most that a path from the vertex gains, the new blocks lowered by 1
            h[:] = 0.0
            G[:NB][self.new.to(F.dev)] -= 1.0
            n = F.settle(pt, h, P, G, 0.0, 3 * sweeps, rest=rest)
            say(f'  h from nothing: {n[0]} sweeps (last rise {n[1]:.1e}, {n[2]} vertices still rising)')
            self.newv, pt.h = F.torch.zeros(F.nv, dtype=F.torch.bool), h.cpu().numpy()
            return
        h[rest] = self.LOW
        keep = G.clone()
        G[:NB][self.new.to(F.dev)] = -1e6
        n = F.settle(pt, h, P, G, 0.0, sweeps, rest=rest)
        say(f'  old blocks alone: {n[0]} sweeps (last rise {n[1]:.1e}, {n[2]} vertices still rising); {int((h > self.LOW / 2).sum())} of {int(self.alive.sum())} vertices have h')
        rest &= h < self.LOW / 2
        self.newv = rest.cpu()                               # vertices that only steps with something new keep alive
        G = keep - 1.0                                       # the new unknowns are not chosen yet: at eta = 0 there are cycles of weight up to 1 a step
        n = F.settle(pt, h, P, G, 0.0, min(sweeps, 20), rest=rest)
        say(f'  all blocks: {n[0]} sweeps (last rise {n[1]:.1e}, {n[2]} vertices still rising); {int((h > self.LOW / 2).sum())} have h')
        pt.h = h.cpu().numpy()


def per_vertex():
    """bytes of the card for a vertex of the working set (marked_lp.MarkedOp: COMPACT=1)"""
    return 40 if E.get('COMPACT', '0') == '1' and FOUR < 0 else 64


def sparse_phi():
    return per_vertex() == 40 and E.get('SPARSE_PHI', '1') == '1'


def bytes_a_row():
    """of the card in the iteration (csrc/marked_rows_compact.cu): 10, a bit, 4 a tile, and the anchor's multipliers"""
    return 10.15 + 4 * ML.anchor_share()


def need_of(F, rows, nv):
    """bytes of the card that a working set takes.  With phi only where it is read: what the last one took besides its rows and vertices, or a guess from the states (2026-12-30: 25 bytes for a place, 104 for a block, 60 for a phi)"""
    if not sparse_phi():
        return 14 * rows + per_vertex() * nv + 4.6e9
    return bytes_a_row() * rows + 40 * nv + (1.03 * F.base if getattr(F, 'base', None) else 1.2e9 + 1100 * F.K)


def short(F):
    """whether h is settled and the rows are chosen by shortlists (Full.choose, Full.settled); SHORT=1, for the present.  Not with DETOUR=1, which has its own rule"""
    return E.get('SHORT', '0') == '1' and F.also is not None and not F.detour


def choose(F, pt, theta, card, maxrows, drop, sweeps, stage=None, fresh=False, cuts=None):
    """steps 1 to 3: the working set as positions of rows, with sources and targets"""
    slim = short(F) and stage is None and cuts is None and int(E.get('BOTH', '0')) and F.slim()
    if not slim:
        h, P, G = F.dense(pt) if stage is None else stage.dense(F, pt)
    takes = lambda rows, nv: need_of(F, rows, nv)            # noqa: E731
    if short(F) and stage is None and cuts is None and int(E.get('BOTH', '0')):
        fits, rest = lambda rows, nv: max(takes(rows, nv) / card, rows / min(maxrows, 2.1e9)), None if slim else ~F.torch.as_tensor(pt.core, device=F.dev)
        bare = False                                         # only the rows with a multiplier have to stay
        while True:
            try:
                if slim:
                    top, cnt, theta, pt.h, e, s, d = F.slim_choose(pt, theta, ~pt.core, drop, sweeps, int(E['BOTH']), fits)
                else:
                    top, cnt, theta, pt.h, e, s, d = F.choose(h, P, G, theta, rest, drop, sweeps, int(E['BOTH']), fits)
                break
            except MemoryError as x:                         # shortlists have no room: passes over all rows, with lists on the host; if that is not enough, only the rows with a multiplier have to stay
                if bare:
                    raise
                say(f'  {x}: once more ' + (f'with the {len(pt.e)} rows that have a multiplier' if slim else 'with passes over all rows'))
            if slim:                                         # out of the except clause: what it caught holds the memory of the card
                F.also[:] = 0
                F.also[pt.e] = 2
                bare = True
            slim, rest, h, P, G, F.cramped = True, None, None, None, None, True
            F.detach()
            F.torch.cuda.empty_cache()
        h = P = G = None
        F.torch.cuda.empty_cache()
        say(f'  all rows: largest violation {top:.2e}; rows with slack below ' + ', '.join(f'{c:g}: {x}' for c, x in zip(F.CUTS, cnt)))
        return top, theta, e, s, d
    if not fresh:                                            # fresh: Stage.enter has just done it
        n, big, left = F.settle(pt, h, P, G, drop, sweeps, rest=None if stage is None else stage.rest(F, pt))
        if F.also is not None and int(E.get('BOTH', '0')):       # then all vertices: the rows of the working set stay in it whatever their slack
            n, big, left = F.settle(pt, h, P, G, 0.0, int(E['BOTH']), rest=F.torch.ones(F.nv, dtype=F.torch.bool, device=F.dev), stall=int(E.get('STALL', '4')))
            theta += big                                     # the worst cycle gains `big` a step, one that gains less is violated too: its rows are up to `big` behind the worst row of their vertex
        pt.h = h.cpu().numpy()
        say(f'  rest settled in {n} sweeps (last rise {big:.1e}, {left} vertices still rising)')
    if stage is not None and stage.wide:                     # rows of new blocks: near with a larger slack
        top, cnt, *_ = F.near(h, P, G, 1e-9, 0)
        stage.last = dict(zip(F.CUTS, cnt), top=top)
        say(f'  all rows: largest violation {top:.2e}; rows with slack below ' + ', '.join(f'{c:g}: {x}' for c, x in zip(F.CUTS, cnt)))
        G[:NB][stage.new.to(F.dev)] += stage.wide - theta
        P[~F.torch.as_tensor(stage.old['phi'], device=F.dev)] += stage.wide - theta
        new = (stage.newv.to(F.dev), stage.wide - theta)
    else:
        new = None
    if F.also is not None:                                   # search/marked_rowgen.py
        up = F.torch.zeros(F.nv, dtype=F.torch.float32, device=F.dev)
        F.sweep(FL.GROW, h, P, G, up)
        point = [h, P, G, up]
        del h, P, G, up
        core = None
        if F.detour and len(pt.e):
            core = F.torch.as_tensor(np.unique(np.concatenate([np.searchsorted(F.first, pt.e, side='right') - 1, F.targets(pt.e)])), device=F.dev)
        top, cnt, e, s, d, sl = F.near_core(point, theta, maxrows, room=min(8e8 * max(1.0, F.torch.cuda.get_device_properties(F.dev).total_memory / 17e9), 2.1e9), core=core, tight=int(F.tight * min(maxrows, card / 45)))
        h = P = G = None
    else:
        top, cnt, e, s, d, sl = F.near(h, P, G, theta, maxrows, new)
    if len(sl):
        theta = min(theta, float(sl.max()) + 1e-6)           # fewer were taken if there are too many
    if stage is not None and new is None:
        stage.last = dict(zip(F.CUTS, cnt), top=top)
    del h, P, G
    F.detach()
    say(f'  all rows: largest violation {top:.2e}; rows with slack below ' + ', '.join(f'{c:g}: {x}' for c, x in zip(F.CUTS, cnt)))
    while True:
        if len(e) > maxrows:                                 # a smaller theta, by the slacks
            theta = min(theta * 0.9, float(np.quantile(sl[::max(1, len(sl) // 10 ** 6)], maxrows / len(e))))
            k = sl < theta
            e, s, d, sl = e[k], s[k], d[k], sl[k]
            continue
        if cuts is not None:                                 # rows that ruled out an earlier step stay
            e, at = np.unique(np.concatenate([e, cuts[0]]), return_index=True)
            s, d = np.concatenate([s, cuts[1]])[at], np.concatenate([d, cuts[2]])[at]
            sl, cuts = np.concatenate([sl, np.full(len(cuts[0]), -9.0, dtype=sl.dtype)])[at], None
        k, nv, i = F.trim(s, d)
        F.torch.cuda.empty_cache()
        need = takes(len(k), nv)
        say(f'  slack < {theta:.4f}: {len(e)} rows; {len(k)} rows on {nv} vertices after trimming ({i} rounds), {need / 1e9:.1f} GB')
        if need <= card:
            return top, theta, e[k], s[k], d[k]
        maxrows = int(len(e) * max(0.5, 0.95 * card / need))


def value_of(op, y, k=50, most=12):
    """Full.gain for the rows of a working set: eta plus the largest gain a step on their cycles"""
    t, best = op.torch, None
    op.park()                                                # frees what the iteration needed
    x = op.expand(t.as_tensor(y, dtype=t.float64, device=op.dev))
    h = x[0]
    for i in range(most):
        h0 = h.clone()
        for j in range(k):
            up = t.zeros(op.nh, dtype=t.float32, device=op.dev)
            op.sweep(FL.GROW, *x, up)
            h += up
            if float(up.max()) < 1e-6:
                return float(y[0])
        rate = float((h - h0).max()) / k
        if best is not None and rate > 0.9 * best:
            break
        best = rate
    return float(y[0]) + min(rate, best)


def relax(F, stage, pt, drop=0.05, sweeps=200, tol=1e-5):
    """The value of phi, f and Theta alone: the least eta for which some h makes every row hold, up to the accuracy of Full.gain; and h for it, raised as little as possible from the point's.
    Changes pt.h and pt.eta.  Returns (value, largest violation left)."""
    t = F.torch
    if stage is None and F.slim():
        return slim_relax(F, pt, sweeps, tol)
    h, P, G = F.dense(pt) if stage is None else stage.dense(F, pt)
    h -= drop * ~t.as_tensor(pt.core, device=F.dev)
    all_, was, n = t.ones(F.nv, dtype=t.bool, device=F.dev), pt.eta, 0
    for i in range(12):                                      # silent steps do not pay eta, so on cycles with many of them the first amount is not enough
        more = F.gain(h.clone(), P, G)
        more += max(0.01 * more, 1e-5, 0.01 * (pt.eta - was) * 2 ** i if i else 0.0)      # too little above the true value it creeps (1 200 sweeps, 2026-12-28)
        G[:NB] -= more
        pt.eta += more
        m, big, left = F.settle(pt, h, P, G, 0.0, sweeps, tol, rest=all_)
        n += m
        if big < 10 * tol:
            break
    pt.h = h.cpu().numpy()
    del h, P, G
    F.detach()
    say(f'  VALUE on all rows {pt.eta:.6f} (the programme had {was:.6f}); h settled in {n} sweeps, {left} vertices still rising, by at most {big:.1e}')
    return pt.eta, big


def slim_relax(F, pt, sweeps=200, tol=1e-5):
    """relax() for tables of which h does not fit on the card three times as doubles (7.8e8 vertices on 16 GB, 2027-01-01; from 1.6e9 on also on 40 GB): passes with h as 32-bit numbers, one copy"""
    was, n, room, i = pt.eta, 0, 64.0, 0
    while i < 12:
        point = F.fixed(pt, room)                            # from the h of the point every time: sweeps at too small an eta lift whatever lies behind a cycle
        more = F.slim_gain(point)
        if i == 0 and max(int(point[0][a:a + (1 << 26)].abs().max()) for a in range(0, F.nv, 1 << 26)) > 1 << 30:
            room *= 64                                       # it would run over
            continue
        say(f'  the worst cycle gains at most {more:.3e} a step')
        if more or i:
            pt.eta += more + max(0.01 * more, 1e-5, 0.01 * (pt.eta - was) * 2 ** i if i else 0.0)
            point = None
            point = F.fixed(pt, room)
        m, big = F.slim_settle(point, sweeps, tol)
        n, i = n + m, i + 1
        say(f'  eta {pt.eta:.7f}: {m} sweeps, last rise {big:.1e}')
        if big < 10 * tol:
            break
    pt.h = F.slim_done(point)
    say(f'  VALUE on all rows {pt.eta:.6f} (the programme had {was:.6f}); h settled in {n} sweeps, the last rise at most {big:.1e}')
    return pt.eta, big


def round_(F, T, pt, iters, theta, card, maxrows, drop, sweeps, tol, move, stage=None, fresh=False, cuts=None, keep=False, fix=False):
    """steps 1 to 4; cuts: rows (places, sources, targets) that are in whatever their slack; keep: the result has the places of the working set as r.rows;
    fix: eta stays what the point has, and only a point that satisfies every row is asked for (FIX_ETA of search/marked_lp.py)"""
    asked = theta
    top, theta, e, s, d = choose(F, pt, theta, card, maxrows, drop, sweeps, stage, fresh, cuts)
    peak = F.torch.cuda.max_memory_allocated(F.dev) / 1e9
    F.torch.cuda.reset_peak_memory_stats(F.dev)
    if callable(move):                                       # search/marked_rowgen.py, Trust: by what the last step did to all rows
        move = move(top)
    if move and stage is not None and not stage.far and theta < asked:      # rows with more slack are left out, so the steps must be smaller too (2026-12-28)
        move *= min(1.0, max(0.1, (theta - pt.eta) / (asked - pt.eta)))
        say(f'  so phi, u and Theta move by at most {move:.4f}')
    core = np.zeros(F.nv, dtype=bool)
    core[s] = True
    ids = np.flatnonzero(core)
    num = np.cumsum(core, dtype=np.int64) - 1
    ed = dict(key=F.key[ids], deg=np.bincount(num[s], minlength=len(ids)).astype(np.uint16), c=F.c.numpy()[e], dst=num[d].astype(np.int32), blk=F.blk[ids])
    rows = e if keep else None
    del num, s, d
    op = ML.MarkedOp(ed, T, tw=FOUR, whole=True, sparse=sparse_phi())
    assert op.nt == (len(pt.wide) if FOUR else 0)
    y = np.zeros(op.nv)
    reps, prep, psgn, pzero = op.full
    y[0], y[op.o_h:op.o_p], y[op.o_p:op.o_u] = pt.eta, pt.h[ids], pt.phi[reps]
    y[op.o_u:op.o_u + op.o_theta], y[op.o_u + op.o_theta:op.o_t] = pt.u[op.cosets], pt.theta[op.pairs]
    if FOUR:
        y[op.o_t:] = pt.wide
    mu = None
    if len(pt.e):
        at = np.minimum(np.searchsorted(e, pt.e), len(e) - 1)      # both rise; the rows with a multiplier are the few
        k, mu = e[at] == pt.e, np.zeros(len(e), dtype=np.float32)
        mu[at[k]] = pt.mu[k]
        say(f'  multipliers: mass {float(mu.sum()):.5f} of {float(pt.mu.sum()):.5f} in the working set, on {int((mu > 0).sum())} rows')
    v = op.viol(y)
    say(f'  start: worst violation {v[1]:.2e} in the working set')
    if move:                                                 # phi, u and Theta stay within `move` of the point: rows left out read them too
        wide = np.full(op.nv - op.o_p, move)
        if stage is not None and stage.far:                  # what no old row reads is free to move further
            old = stage.old
            wide[:op.np_][~old['phi'][reps]] = stage.far
            wide[op.o_u - op.o_p:op.o_u - op.o_p + op.o_theta][stage.new.numpy()[op.cosets]] = stage.far
            wide[op.o_u - op.o_p + op.o_theta:][~old['theta'][op.pairs]] = stage.far
        lo, hi = (op.torch.as_tensor(y[op.o_p:] + q * wide, dtype=op.real, device=op.dev) for q in (-1, 1))
        op.box = (op.o_p, lo, hi)
        op.lib.cols_box(op.o_p, op.ptr(lo), op.ptr(hi))
    if fix:
        op.chi -= pt.eta
    r = FL.solve(op, fixed=fix, tol=tol, max_iter=iters, y0=y, mu0=mu, omega0=float(E.get('OMEGA0', '0')) or pt.omega or 1e-4, omega_min=float(E.get('OMEGA_MIN', '1e-6')), omega_max=float(E.get('OMEGA_MAX', 'inf')) if 0 < move <= float(E.get('SMALL', '0.005')) else math.inf, log=lambda m: print(m, flush=True), log_every=float(E.get('LOG_EVERY', '60')))
    E.pop('OMEGA0', None)
    old, y = y, r.y
    if fix:
        op.chi += pt.eta
        y[0] = r.primal_obj = r.dual_obj = pt.eta
    if move:
        op.lib.cols_box(0, None, None)
        op.box = None
    r.value, r.move = value_of(op, y), move
    step = np.abs(y - old)
    say('  largest change, and at the bound: ' + ', '.join(f'{n} {step[a:b].max():.2e} ({int((step[a:b] > 0.999 * move).sum())})' for n, a, b in (('h', op.o_h, op.o_p), ('phi', op.o_p, op.o_u), ('u', op.o_u, op.o_u + op.o_theta), ('Theta', op.o_u + op.o_theta, op.o_t))))
    pt.eta, pt.h[ids], pt.core, pt.omega, pt.it = float(y[0]), y[op.o_h:op.o_p], core, float(r.omega), pt.it + r.iterations
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    k = np.flatnonzero((reps[at] == prep) & ~pzero)
    pt.phi[k] = psgn[k] * y[op.o_p:op.o_u][at[k]]
    if stage is not None:
        for f, i in (('phi', k), ('theta', op.pairs)):
            stage.seen[f][i] = True
    pt.u[op.cosets] = y[op.o_u:op.o_u + op.o_theta]
    pt.u[ML.images(op.cosets)[1]] = y[op.o_u:op.o_u + op.o_theta]
    pt.theta[op.pairs] = y[op.o_u + op.o_theta:op.o_t]
    if FOUR:
        pt.wide = y[op.o_t:].copy()
    k = np.flatnonzero(r.mu > 0)
    pt.e, pt.mu, r.rows = e[k], r.mu[k], rows
    F.base = op.torch.cuda.max_memory_allocated(op.dev) - bytes_a_row() * len(e) - 40 * len(ids)
    if op.compact:
        say(f'  the anchor had multipliers on {op.most:.4f} of the rows at most (room for {ML.anchor_share()}); besides rows and vertices {F.base / 1e9:.2f} GB')
    say(f'  card: at most {op.torch.cuda.max_memory_allocated(op.dev) / 1e9:.2f} GB, for choosing the rows {peak:.2f}; {len(k)} rows with a multiplier; eta {r.primal_obj:.7f}, dual {r.dual_obj:.7f}, KKT {r.kkt:.1e} after {r.iterations} ({pt.it} in all)')
    return top, r


def main():
    graph, state = sys.argv[1:3]
    tabs = E.get('TABLES', graph)                            # the prefix of the table, if it is not the graph's
    T = ML.load_table(tabs)
    F = Full(graph)
    if os.path.exists(state):
        pt = Point.load(state)
        say(f'going on after {pt.it} iterations, eta {pt.eta:.7f}')
    else:
        pt = Point(F.nv, len(T['tab']))
        start(F, T, pt, E.get('START', 'P2'))
    its, thetas, moves = ([float(x) for x in E.get(k, d).split()] for k, d in (('ITERS', '4000'), ('THETA', '0.04'), ('MOVE', '0.005')))      # one a round, the last one from then on
    tol, now = float(E.get('TOL', '5e-6')), lambda a, i: a[min(i, len(a) - 1)]   # noqa: E731
    for rnd in range(int(E.get('ROUNDS', '10'))):
        say(f'round {rnd}')
        top, r = round_(F, T, pt, int(now(its, rnd)), now(thetas, rnd), float(E.get('CARD', '15.3e9')), int(float(E.get('MAXROWS', '4.5e8'))), float(E.get('DROP', '0.05')), int(E.get('SWEEPS', '40')), tol, now(moves, rnd))
        F.torch.cuda.empty_cache()
        pt.save(state)
        say(f'ROUND {rnd}: before it the largest violation on all rows {top:.2e}; LP eta {r.primal_obj:.7f} dual {r.dual_obj:.7f} KKT {r.kkt:.1e}')


if __name__ == '__main__':
    main()
