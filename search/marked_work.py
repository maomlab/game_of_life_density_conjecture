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
env START='P2' (SEA_CERT= SEA_TABLE=) or START='a.npz:graphA b.npz:graphB ...' (their mean, the rest from period 2), ROUNDS, ITERS='4000 8000 ...', THETA=0.04, MAXROWS, CARD=14.0e9 (bytes for the LP), DROP=0.05, SWEEPS=40, MOVE=0.005 (0: no bound)"""
import ctypes
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG            # noqa: E402
import marked_lp as ML               # noqa: E402
import strip_fast_lp as FL           # noqa: E402
import strip_sym as SY               # noqa: E402

E = os.environ
T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731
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
        self.e, self.mu, self.omega, self.core, self.it = np.zeros(0, np.int64), np.zeros(0, np.float32), None, np.zeros(nv, dtype=bool), 0

    F = ('eta', 'h', 'phi', 'u', 'theta', 'e', 'mu', 'omega', 'core', 'it')

    def save(self, path, **more):
        np.savez(path + '.tmp.npz', **{f: getattr(self, f) for f in self.F if getattr(self, f) is not None}, **more)
        os.replace(path + '.tmp.npz', path)

    @classmethod
    def load(cls, path):
        Z, o = np.load(path), cls.__new__(cls)
        for f in cls.F:
            setattr(o, f, (Z[f] if Z[f].ndim else Z[f].item()) if f in Z.files else None)
        return o


class Full:
    """all rows, in main memory; they go through the card in pieces"""

    def __init__(self, graph, dev='cuda:0', piece=1 << 27):
        import torch
        from gol_density import strips as S
        self.torch, self.dev, self.lib = torch, dev, ML.library()
        self.nv, self.N = (int(x) for x in np.fromfile(graph + '.meta', dtype=np.int64)[:2])
        rd = lambda e, dt: np.fromfile(f'{graph}.{e}', dtype=dt)   # noqa: E731
        self.key, self.deg, self.blk = rd('key', np.uint64), rd('deg', np.uint16), rd('blk', np.uint32)
        self.first = np.concatenate([[0], np.cumsum(self.deg, dtype=np.int64)])
        assert self.first[-1] == self.N and (self.deg > 0).all()
        self.c, self.dst = torch.empty(self.N, dtype=torch.uint8, pin_memory=True), torch.empty(self.N, dtype=torch.int32, pin_memory=True)
        for t, e in ((self.c, 'c'), (self.dst, 'dst')):
            with open(f'{graph}.{e}', 'rb', buffering=0) as f:
                b, o = memoryview(t.numpy()).cast('B'), 0
                while o < len(b):
                    o += f.readinto(b[o:o + (1 << 30)])
        self.dst.numpy()[self.first[:-1]] |= np.int32(-(1 << 31))
        self.pieces, v = [], 0
        while v < self.nv:
            w = int(np.searchsorted(self.first, self.first[v] + piece, side='right')) - 1
            e0, e1 = int(self.first[v]), int(self.first[w])
            self.pieces.append((v, w, e0, e1, (np.searchsorted(self.first[v:w] - e0, np.arange(0, e1 - e0, FL.TILE)) - 1 + v).astype(np.int32)))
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
        self.kd = None
        say(f'{self.nv} vertices, {self.N} rows in main memory, {len(self.pieces)} pieces')

    def attach(self):
        if self.kd is None:
            self.kd, self.pd = self.torch.as_tensor(self.key.view(np.int64), device=self.dev), self.torch.as_tensor(self.blk.view(np.int32), device=self.dev)

    def detach(self):
        self.kd = self.pd = None
        self.torch.cuda.empty_cache()

    def dense(self, pt):
        """what the rows read of a point, on the card: h, P, G"""
        t, dev = self.torch, self.dev
        u, th = t.as_tensor(pt.u, device=dev), t.as_tensor(pt.theta, device=dev)[self.pair]
        G = t.empty(NB, dtype=t.float64, device=dev)
        for i in range(0, NB, 1 << 24):
            code = t.arange(i, i + (1 << 24), device=dev)
            x, y, m = ML.planes(code)
            s = t.zeros(len(code), dtype=t.float64, device=dev)
            for q in self.moves:
                s += u[ML.join(q[x], q[y], q[m])]
            G[i:i + (1 << 24)] = u[i:i + (1 << 24)] - s / 8 + th[x | y << 9] - th[y | (x ^ m) << 9] + ((x >> 7) & 1) + ((y >> 7) & 1) - 1 - pt.eta
        return t.as_tensor(pt.h, device=dev), t.as_tensor(pt.phi, device=dev), G

    def sweep(self, mode, h, P, G, gh=None, stats=None, each=None):
        """a pass over all rows; each(piece, r, dst on the card) after a piece of RESID"""
        t, z = self.torch, ctypes.c_void_p(None)
        self.attach()
        p = lambda a: ctypes.c_void_p(a.data_ptr()) if a is not None else z   # noqa: E731
        st = FL.Step(0, 0, 0, 0, 0)
        for q in self.pieces:
            v, w, e0, e1, vt = q
            c, d, vt = self.c[e0:e1].to(self.dev, non_blocking=True), self.dst[e0:e1].to(self.dev, non_blocking=True), t.as_tensor(vt, device=self.dev)
            rows = ML.Rows(self.nv, e1 - e0, p(self.kd), p(c), p(d), p(vt), p(self.top), p(self.tb), None, None, None, None, p(self.own), p(self.pd), NB)
            out = t.empty(e1 - e0, dtype=t.float32, device=self.dev) if mode == FL.RESID else gh
            assert self.lib.rows_sweep(mode, ctypes.byref(rows), ctypes.byref(st), p(h), p(P), p(G), z, z, z, p(out), z, z, p(stats)) == 0
            if each is not None:
                each(q, out, c, d)

    def settle(self, pt, h, P, G, drop, sweeps, tol=1e-6):
        """step 1"""
        t = self.torch
        rest = ~t.as_tensor(pt.core, device=self.dev)
        h -= drop * rest
        for i in range(sweeps):
            up = t.zeros(self.nv, dtype=t.float32, device=self.dev)
            self.sweep(FL.GROW, h, P, G, up)
            up *= rest
            h += up
            big = float(up.max())
            if big < tol:
                break
        return i + 1, big, int((up > tol).sum())

    CUTS = (-1e-2, -1e-3, -1e-4, -1e-5, 0, 1e-4, 1e-3, 3e-3, 0.01, 0.02, 0.05, 0.1)

    def near(self, h, P, G, theta, cap):
        """step 2: (largest violation, rows with slack < every cut, the rows with slack < theta as arrays e, source, target, slack on the host); theta goes down if more than cap rows are nearer"""
        t = self.torch
        n, top, got = t.zeros(len(self.CUTS), dtype=t.int64, device=self.dev), [-1e9], []
        first = t.as_tensor(self.first[:-1], device='cpu')

        def each(q, r, c, d):
            v, w, e0, e1, _ = q
            top[0] = max(top[0], float(r.max()))
            for i, x in enumerate(self.CUTS):
                n[i] += (r > -x).sum()
            e = (r > -theta).nonzero().ravel()
            s = t.searchsorted(first[v:w].to(self.dev) - e0, e, right=True) - 1 + v
            got.append([a.cpu().numpy() for a in (e + e0, s.int(), d[e] & 0x7FFFFFFF, -r[e])])
        self.sweep(FL.RESID, h, P, G, each=each)
        e, s, d, sl = (np.concatenate([g[i] for g in got]) for i in range(4))
        return top[0], n.tolist(), e, s, d, sl

    def trim(self, s, d, tight=None):
        """step 3: which rows lie between vertices with a row in and a row out"""
        t = self.torch
        s, d = t.as_tensor(s, device=self.dev), t.as_tensor(d, device=self.dev)
        at = None
        for i in range(2000):
            good = (t.bincount(s, minlength=self.nv) > 0) & (t.bincount(d, minlength=self.nv) > 0)
            k = good[s] & good[d]
            n = int(k.sum())
            if n == len(s):
                break
            k = k.nonzero().ravel()
            at = k if at is None else at[k]
            s, d = s[k], d[k]
        return (np.arange(len(s)) if at is None else at.cpu().numpy()), int(good.sum()), i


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
        mu = Z['mu']
        e = np.flatnonzero(mu > 0)
        deg = np.fromfile(graph + '.deg', dtype=np.uint16)
        src = np.searchsorted(np.cumsum(deg, dtype=np.int64), e, side='right')
        ms.append((at[src], np.fromfile(graph + '.c', dtype=np.uint8)[e], mu[e]))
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
        cc, e = F.c.numpy(), np.full(len(v), -1, dtype=np.int64)
        for j in range(int(F.deg.max())):                    # the j-th row of the vertex
            k = np.flatnonzero((e < 0) & (j < F.deg[v]))
            if not len(k):
                break
            hit = cc[F.first[v[k]] + j] == c[k]
            e[k[hit]] = F.first[v[k[hit]]] + j
        ok = e >= 0
        o = np.argsort(e[ok])
        pt.e, pt.mu = e[ok][o], m[ok][o].astype(np.float32)
        say(f'multipliers of {len(v)} rows, {int((~ok).sum())} of them not in the whole graph; mass {pt.mu.sum():.4f}')
    say(f'start: mean of {len(pts)} points; h on {int((acc["h"][1] > 0).sum())} vertices, phi on {int((acc["phi"][1] > 0).sum())} letters, f on {int((acc["u"][1] > 0).sum())} blocks')


def choose(F, pt, theta, card, maxrows, drop, sweeps):
    """steps 1 to 3: the working set as positions of rows, with sources and targets"""
    h, P, G = F.dense(pt)
    n, big, left = F.settle(pt, h, P, G, drop, sweeps)
    pt.h = h.cpu().numpy()
    say(f'  rest settled in {n} sweeps (last rise {big:.1e}, {left} vertices still rising)')
    top, cnt, e, s, d, sl = F.near(h, P, G, theta, maxrows)
    del h, P, G
    F.detach()
    say(f'  all rows: largest violation {top:.2e}; rows with slack below ' + ', '.join(f'{c:g}: {x}' for c, x in zip(F.CUTS, cnt)))
    while True:
        if len(e) > maxrows:                                 # a smaller theta, by the slacks
            theta = min(theta * 0.9, float(np.quantile(sl[::max(1, len(sl) // 10 ** 6)], maxrows / len(e))))
            k = sl < theta
            e, s, d, sl = e[k], s[k], d[k], sl[k]
            continue
        k, nv, i = F.trim(s, d)
        F.torch.cuda.empty_cache()
        need = 14 * len(k) + 64 * nv + 1.5e9
        say(f'  slack < {theta:.4f}: {len(e)} rows; {len(k)} rows on {nv} vertices after trimming ({i} rounds), {need / 1e9:.1f} GB')
        if need <= card:
            return top, theta, e[k], s[k], d[k]
        maxrows = int(len(e) * max(0.5, 0.95 * card / need))


def round_(F, T, pt, iters, theta, card, maxrows, drop, sweeps, tol, move):
    top, theta, e, s, d = choose(F, pt, theta, card, maxrows, drop, sweeps)
    core = np.zeros(F.nv, dtype=bool)
    core[s] = True
    ids = np.flatnonzero(core)
    num = np.cumsum(core, dtype=np.int64) - 1
    ed = dict(key=F.key[ids], deg=np.bincount(num[s], minlength=len(ids)).astype(np.uint16), c=F.c.numpy()[e], dst=num[d].astype(np.int32), blk=F.blk[ids])
    del num, s, d
    op = ML.MarkedOp(ed, T, whole=True)
    y = np.zeros(op.nv)
    reps, prep, psgn, pzero = op.full
    y[0], y[op.o_h:op.o_p], y[op.o_p:op.o_u] = pt.eta, pt.h[ids], pt.phi[reps]
    y[op.o_u:op.o_u + op.o_theta], y[op.o_u + op.o_theta:op.o_t] = pt.u[op.cosets], pt.theta[op.pairs]
    mu = None
    if len(pt.e):
        at = np.minimum(np.searchsorted(pt.e, e), len(pt.e) - 1)
        mu = np.where(pt.e[at] == e, pt.mu[at], 0).astype(np.float32)
        say(f'  multipliers: mass {float(mu.sum()):.5f} of {float(pt.mu.sum()):.5f} in the working set, on {int((mu > 0).sum())} rows')
    v = op.viol(y)
    say(f'  start: worst violation {v[1]:.2e} in the working set')
    if move:                                                 # phi, u and Theta stay within `move` of the point: rows left out read them too
        lo, hi = (op.torch.as_tensor(y[op.o_p:] + q, device=op.dev) for q in (-move, move))
        op.box = (op.o_p, lo, hi)
        op.lib.cols_box(op.o_p, op.ptr(lo), op.ptr(hi))
    r = FL.solve(op, tol=tol, max_iter=iters, y0=y, mu0=mu, omega0=float(E.get('OMEGA0', '0')) or pt.omega or 1e-4, omega_min=float(E.get('OMEGA_MIN', '1e-6')), log=lambda m: print(m, flush=True), log_every=float(E.get('LOG_EVERY', '60')))
    E.pop('OMEGA0', None)
    old, y = y, r.y
    if move:
        op.lib.cols_box(0, None, None)
        op.box = None
    step = np.abs(y - old)
    say('  largest change, and at the bound: ' + ', '.join(f'{n} {step[a:b].max():.2e} ({int((step[a:b] > 0.999 * move).sum())})' for n, a, b in (('h', op.o_h, op.o_p), ('phi', op.o_p, op.o_u), ('u', op.o_u, op.o_u + op.o_theta), ('Theta', op.o_u + op.o_theta, op.o_t))))
    pt.eta, pt.h[ids], pt.core, pt.omega, pt.it = float(y[0]), y[op.o_h:op.o_p], core, float(r.omega), pt.it + r.iterations
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    k = np.flatnonzero((reps[at] == prep) & ~pzero)
    pt.phi[k] = psgn[k] * y[op.o_p:op.o_u][at[k]]
    pt.u[op.cosets] = y[op.o_u:op.o_u + op.o_theta]
    pt.u[ML.images(op.cosets)[1]] = y[op.o_u:op.o_u + op.o_theta]
    pt.theta[op.pairs] = y[op.o_u + op.o_theta:op.o_t]
    k = np.flatnonzero(r.mu > 0)
    pt.e, pt.mu = e[k], r.mu[k]
    say(f'  card: at most {op.torch.cuda.max_memory_allocated(op.dev) / 1e9:.2f} GB; {len(k)} rows with a multiplier; eta {r.primal_obj:.7f}, dual {r.dual_obj:.7f}, KKT {r.kkt:.1e} after {r.iterations} ({pt.it} in all)')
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
        top, r = round_(F, T, pt, int(now(its, rnd)), now(thetas, rnd), float(E.get('CARD', '14.0e9')), int(float(E.get('MAXROWS', '4.5e8'))), float(E.get('DROP', '0.05')), int(E.get('SWEEPS', '40')), tol, now(moves, rnd))
        F.torch.cuda.empty_cache()
        pt.save(state)
        say(f'ROUND {rnd}: before it the largest violation on all rows {top:.2e}; LP eta {r.primal_obj:.7f} dual {r.dual_obj:.7f} KKT {r.kkt:.1e}')


if __name__ == '__main__':
    main()
