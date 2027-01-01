"""An exact eta = 0 certificate for a marked strip programme whose value is 0 (2026-12-27, ROADMAP P.5).  The route of search/strip_fast_exact.py:

  phase 2  at eta = 0, minimize the sum of max(residual, -EPS2) over the rows that are nearly tight at the given point, in 64 bits.  At the optimum the rows that must be tight have slack 0
           and all others slack EPS2; rows outside that the point violates or nearly touches join and it is solved again;
           The first-order method brings the point near; as soon as few rows are undecided, Newton steps on the active rows end it (2027-01-01; search/tight_card.py on the card, csrc/tight_point.cpp on the processor with NEWTON_CARD=0 or where the card is too small; NEWTON=0: none);
  phase 3  the tight rows as integer equations in h, phi, f, Theta, solved exactly by csrc/tight_solve.cpp; everything else rounded to multiples of 16 / D;
  phase 4  every row, silent steps included, in integers by csrc/marked_bf.c.
Only phase 4, and the independent search/marked_check.py after it, count as proof.

f in integers: a value on every pair {block, its flip}, sum 0 over the eight images.  If rows read every image of a block, the smallest pair of its class is minus the weighted sum of the
others; otherwise the images that no row reads carry the balance.  Theta: one integer on every class of pair blocks.
The ties on four columns (TIME_WIDTH as in search/marked_lp.py, 2026-12-30): one integer on every column of marked_lp.FourTies, further unknowns after Theta.

usage: marked_exact.py GRAPH POINT.npz OUT        env EPS=1e-4 (slack THETA * EPS counts as nearly tight) THETA=100 EPS2=1e-5 MAXCAND=2.5e7 TOL2A='1e-4 1e-5 1e-6' TOL2=1e-9 MAXIT2=500000 LOG2Q=26 ODD=10000 (largest odd factor of the denominator) CKPT2=900 WHOLE=1"""
import os
import subprocess
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_graph as MG                          # noqa: E402
import marked_lp as ML                             # noqa: E402
import strip_fast_exact as FE                      # noqa: E402
import strip_fast_lp as FL                         # noqa: E402
import strip_sym as SY                             # noqa: E402
from gol_density import pdhg, strips as S          # noqa: E402

E = os.environ
T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731


def block_basis(code):
    """The window term without chi, G = f + Theta(x, y) - Theta(y, z), on the blocks `code` as an integer csr matrix on the free unknowns (f, Theta).
    Returns (matrix, number of f, pairs = the class of every Theta, coset of every f, info for check_blocks)."""
    import scipy.sparse as sp
    im = ML.images(code)
    qs, q = np.unique(np.minimum(im[0], im[1]), return_inverse=True)
    iq = ML.images(qs)
    cs, cq = np.unique(iq.min(axis=0), return_inverse=True)
    size_q = 1 + (iq[1] != qs)
    s = np.sort(ML.images(cs), axis=0)
    size_c = 1 + (s[1:] != s[:-1]).sum(axis=0)
    whole = np.bincount(cq, size_q, len(cs)) == size_c               # every image is read by a row
    o = np.lexsort((qs, size_q, cq))
    first = np.concatenate([[True], cq[o][1:] != cq[o][:-1]])
    dep = np.zeros(len(qs), dtype=bool)
    dep[o[first]] = whole[cq[o[first]]]                              # the smallest pair of a class read as a whole
    unk = np.where(dep, -1, np.cumsum(~dep) - 1)
    nf = int((~dep).sum())
    # per coset its row over the unknowns
    lead = np.full(len(cs), -1, dtype=np.int64)
    lead[cq[dep]] = np.flatnonzero(dep)
    i = np.flatnonzero(~dep & whole[cq])                             # these enter the dependent one of their class
    l = lead[cq[i]]
    assert (size_q[i] % size_q[l] == 0).all()
    own = np.flatnonzero(~dep)
    C = sp.coo_matrix((np.concatenate([np.ones(len(own), np.int64), -(size_q[i] // size_q[l])]), (np.concatenate([own, l]), np.concatenate([unk[own], unk[i]]))), shape=(len(qs), nf)).tocsr()
    x, y, m = ML.planes(code)
    A, B = ML.pair_class(x, y), ML.pair_class(y, x ^ m)
    pairs, ab = np.unique(np.concatenate([A, B]), return_inverse=True)
    n = np.arange(len(code))
    one = np.ones(len(code), np.int64)
    Th = sp.coo_matrix((np.concatenate([one, -one]), (np.concatenate([n, n]), ab)), shape=(len(code), len(pairs))).tocsr()
    M = sp.hstack([C[q], Th]).tocsr()
    M.sum_duplicates()
    M.eliminate_zeros()
    return M, nf, pairs, qs[~dep]


def check_blocks(code, F):
    """F, integers on the blocks that the rows read: the graph is folded by the flip, so a block stands for its flip too, with the same value.  F then sums to 0 over the eight images of every block,
    or some image is read by no row (the images outside share the balance equally, a real number each, which keeps the flip).  Returns the number of blocks of the second kind."""
    im = ML.images(code)
    both, i = np.unique(np.concatenate([code, im[1]]), return_index=True)
    val = np.concatenate([F, F])
    at = np.minimum(np.searchsorted(both, im), len(both) - 1)
    have, f = both[at] == im, val[i][at]
    assert have[:2].all() and (f[0] == F).all() and (f[1] == F).all(), 'f is not invariant under the flip'
    tot, out = np.where(have, f, 0).sum(axis=0), (~have).sum(axis=0)
    assert (tot[out == 0] == 0).all(), 'f does not sum to 0 over the images of a block'
    return int((out > 0).sum())


def where(mask):
    """the places of True, in pieces: nonzero on the card takes at most 2^31 - 1 elements"""
    return np.concatenate([(mask[i:i + (1 << 30)].nonzero().ravel() + i).cpu().numpy() for i in range(0, len(mask), 1 << 30)])


def program(name, *more):
    """bin/NAME, built from csrc/NAME.cpp if that is newer"""
    exe, src = (os.path.join(ML.ROOT, *p) for p in (('bin', name), ('csrc', name + '.cpp')))
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(['g++', '-O3', '-std=c++17', '-march=x86-64-v3', *more, '-o', exe, src], check=True)
    return exe


def newton(out, Q, cand, x, tight, eps2, seconds=7200, cut=30):
    """The end of phase 2 on the rows `cand` by Newton steps on the active rows, from x and the rows `tight` (numbers of rows of the graph, known or taken to be tight).
    Only rows with slack below cut * eps2 take part; if the new point violates another one it joins.  Returns (x, tight rows) or None"""
    import scipy.sparse as sp
    use = None
    for turn in range(8):
        if use is None:
            use = np.union1d(cand[Q.slack(cand, x) < cut * eps2], tight)
        parts = [Q.rows(use[a:a + (1 << 21)]) for a in range(0, len(use), 1 << 21)]
        A, b = sp.vstack([p[0].astype(np.int16) for p in parts]).tocsr(), np.concatenate([p[1] for p in parts])
        del parts
        known, got = np.isin(use, tight), None
        if E.get('NEWTON_CARD', '1') != '0' and Q.op.torch.cuda.is_available():
            import tight_card
            try:
                got = tight_card.settle(A.indptr, A.indices, A.data, b, x, known, eps2, seconds, device=Q.op.dev, say=lambda m: print(m, flush=True))
            except Q.op.torch.cuda.OutOfMemoryError:
                print('the Newton steps do not fit on the card: on the processor', flush=True)
            Q.op.torch.cuda.empty_cache()
        if got is None:
            exe = program('tight_point', '-fopenmp')
            with open(out + '.tp.in', 'wb') as fh:
                np.array([len(use), Q.n, A.nnz], dtype=np.int64).tofile(fh), np.array([eps2]).tofile(fh)
                A.indptr.astype(np.int64).tofile(fh), A.indices.astype(np.int32).tofile(fh), A.data.tofile(fh), b.astype(np.float64).tofile(fh), x.astype(np.float64).tofile(fh)
                known.astype(np.uint8).tofile(fh)
            with subprocess.Popen([exe, out + '.tp.in', out + '.tp.out', str(seconds)], stdout=subprocess.PIPE, text=True) as r:
                for m in r.stdout:
                    print(m, end='', flush=True)
            with open(out + '.tp.out', 'rb') as fh:
                got = r.returncode, np.fromfile(fh, dtype=np.float64, count=Q.n), np.fromfile(fh, dtype=np.float64, count=len(use)), np.fromfile(fh, dtype=np.uint8).astype(bool)
            for f in ('.tp.in', '.tp.out'):
                os.remove(out + f)
        del A, b
        code, x1, _, T = got
        if code:
            say(f'Newton steps: not settled (code {code})')
            return None
        x, tight = x1, use[T]
        more = np.setdiff1d(cand[Q.slack(cand, x) < 0.99 * eps2], use)
        say(f'Newton steps: {len(tight)} rows tight; {len(more)} of the rows left out have slack below {0.99 * eps2:g}')
        if not len(more):
            return x, tight
        use = np.union1d(use, more)
    return None


class Problem:
    """The rows of a graph as integer equations over (h, phi, f, Theta), and as the 64-bit operator of phase 2."""

    def __init__(self, op, ed, T):
        self.op, self.ed = op, ed
        self.nv, self.np_, self.K = op.nh, op.np_, op.K
        self.M, self.nf, self.pairs, self.fcos = block_basis(op.codes)
        assert np.array_equal(self.pairs, op.pairs)
        self.nth, self.nw = len(self.pairs), len(op.codes)
        import scipy.sparse as sp
        self.M1 = sp.vstack([self.M, sp.csr_matrix((1, self.M.shape[1]), dtype=np.int64)]).tocsr()         # the last row: silent steps
        self.nt = op.nt if op.tw < 0 else 0
        self.o_t = self.nv + self.np_ + self.nf + self.nth
        self.n = self.o_t + self.nt
        self.pi, self.ps = op.pi.cpu().numpy().astype(np.int64), op.ps.cpu().numpy().astype(np.int64)
        TOP, BOT = S._topbot()
        self.top, self.tb = np.asarray(TOP, dtype=np.int64), np.array([SY.flip_pair(int(g)) for g in BOT], dtype=np.int64)
        self.own = op.own.cpu().numpy().astype(np.int64)
        self.chi = op.chi.cpu().numpy().astype(np.int64)

    def parts(self, e):
        """source, target, columns and signs of the two phi entries (sign 0: none), number of the block (nw: a silent step)"""
        ed = self.ed
        v = np.searchsorted(self.op.first, e, side='right') - 1
        by, d, blk, key = ed['c'][e].astype(np.int64), ed['dst'][e].astype(np.int64), ed['blk'][v].astype(np.int64), ed['key'][v].astype(np.int64)
        c, mp, mq = by & 63, (by >> 6) & 1, by >> 7
        k, q, ow = (key >> 25) & 0x1FFFFFF, key & 0x1FFFFFF, self.own[((key >> 50) << 6) | c]
        su = ((blk >> 30) & 1 & mp) == 1
        sl = (((blk >> 31) & mq) == 1) & ~su
        sil = su | sl
        jp, jq = k * 64 + np.where(sil, c, self.top[c] | mp << 4 | ow << 5), q * 64 + np.where(sil, c, self.tb[c] | mq << 4 | ow << 5)
        code = (blk & 0x3FFFFFFF) << 3 | mp | ow << 1 | mq << 2
        w = np.where(sil, self.nw, np.minimum(np.searchsorted(self.op.codes, code), self.nw - 1))
        assert (self.op.codes[w[~sil]] == code[~sil]).all()
        self.tie = ML.FourTies.entries(self.op.tw, ed['blk'][v], by, ow, sil) if self.nt else []            # of these rows
        return v, d, self.pi[jp], np.where(sl, 0, self.ps[jp]), self.pi[jq], np.where(su, 0, self.ps[jq]), w

    def rhs(self, w):
        return -np.concatenate([self.chi, [0]])[w]

    def rows(self, e):
        import scipy.sparse as sp
        v, d, p1, s1, p2, s2, w = self.parts(e)
        i, one, W = np.arange(len(e)), np.ones(len(e), np.int64), self.M1[w].tocoo()
        ts = [s.astype(np.int64) * (-1 if q == 1 else 1) for q, (_, s) in enumerate(self.tie)]
        A = sp.coo_matrix((np.concatenate([one, -one, s1, s2, W.data] + ts), (np.concatenate([i, i, i, i, W.row] + [i] * len(ts)),
                                                                              np.concatenate([d, v, self.nv + p1, self.nv + p2, self.nv + self.np_ + W.col.astype(np.int64)] + [self.o_t + c.astype(np.int64) for c, _ in self.tie]))),
                          shape=(len(e), self.n)).tocsr()
        A.eliminate_zeros()
        return A, self.rhs(w)

    def slack(self, e, x, piece=1 << 22):
        """slack at eta = 0 of the rows e at x, in 64 bits on the processor"""
        W, out = self.M1 @ x[self.nv + self.np_:self.o_t], np.empty(len(e))
        for a in range(0, len(e), piece):
            v, d, p1, s1, p2, s2, w = self.parts(e[a:a + piece])
            r = x[d] - x[v] + s1 * x[self.nv + p1] + s2 * x[self.nv + p2] + W[w] - self.rhs(w)
            for q, (c, s) in enumerate(self.tie):
                r += x[self.o_t + c] * s * (-1 if q == 1 else 1)
            out[a:a + piece] = -r
        return out

    def compact(self, e):
        v, d, p1, s1, p2, s2, w = self.parts(e)
        uh, up = np.zeros(self.nv, dtype=bool), np.zeros(self.np_, dtype=bool)
        uh[v[v != d]] = uh[d[v != d]] = True
        up[p1[s1 != 0]] = up[p2[s2 != 0]] = True
        ut = np.zeros(self.nt, dtype=bool)
        for c_, s_ in self.tie:
            ut[c_[s_ != 0]] = True
        it, kw = np.maximum(np.cumsum(ut) - 1, 0), {}
        if self.nt:
            (a_, one_), (b_, _), *rest = [(it[c_], s_) for c_, s_ in self.tie]
            if self.op.tw == -6:                             # without Psi
                one_ = np.zeros_like(one_)
            assert (one_ >= 0).all()
            kw = dict(time=(a_, b_, one_, int(ut.sum())), more=rest)
        ih, ip, z = np.cumsum(uh) - 1, np.cumsum(up) - 1, lambda i: np.maximum(i, 0)
        return FE.EdgeOperator(z(ih[v]), z(ih[d]), z(ip[p1]), s1, z(ip[p2]), s2, w, self.M1, self.rhs(w), int(uh.sum()), int(up.sum()), **kw), \
            np.concatenate([np.flatnonzero(uh), self.nv + np.flatnonzero(up), self.nv + self.np_ + np.arange(self.nf + self.nth), self.o_t + np.flatnonzero(ut)])

    def from_point(self, Z):
        """(h, phi, f, Theta) of a saved point"""
        y = np.zeros(self.op.nv)
        o = self.op
        reps = o.full[0]
        y[o.o_h:o.o_p], y[o.o_p:o.o_u], y[o.o_u:o.o_u + o.o_theta], y[o.o_u + o.o_theta:o.o_t] = Z['h'], Z['phi'][reps >> 6, reps & 63], Z['u'], Z['theta']
        u, th = y[o.o_u:o.o_u + o.o_theta], y[o.o_u + o.o_theta:o.o_t]
        pr, pc, pv = (t.cpu().numpy() for t in (o.pr, o.pc, o.pv))
        F = np.bincount(pr, np.where(pc < o.o_theta, pv * np.concatenate([u, th])[pc], 0), self.nw)
        cos = ML.images(o.codes)[:2].min(axis=0)
        first = np.unique(cos, return_index=True)
        wide = np.zeros(self.nt)
        if self.nt and 'wide' in Z:
            at = np.minimum(np.searchsorted(Z['wide_id'], o.tid), len(Z['wide_id']) - 1)
            wide = np.where(Z['wide_id'][at] == o.tid, Z['wide'][at], 0.0)
        return np.concatenate([y[o.o_h:o.o_u], F[first[1][np.searchsorted(first[0], self.fcos)]], th, wide])

    def residuals(self, x):
        """residual of every row at eta = 0 (float32, on the card)"""
        o, t = self.op, self.op.torch
        f = self.M @ x[self.nv + self.np_:self.o_t] + self.chi
        G = t.zeros_like(o.gG)
        G[o.gi] = t.as_tensor(f, device=o.dev)
        if self.nt:
            G[o.tpos] = t.as_tensor(x[self.o_t:], device=o.dev)[o.tat] * o.tsg
        xs = t.as_tensor(np.concatenate([[0.0], x[:self.nv + self.np_], np.zeros(o.nv - o.o_u)]), device=o.dev)
        P = t.empty_like(o.gP)
        assert o.lib.phi_expand(len(P), o.ptr(o.code), o.ptr(xs[o.o_p:o.o_u]), o.ptr(P)) == 0
        r = t.empty(o.N, dtype=t.float32, device=o.dev)
        o.sweep(FL.RESID, xs[o.o_h:o.o_p], P, G, r)
        return r


def look(Q, x, tight, near):
    """(the nearly tight rows at x, the largest residual of a row that is not in `tight`)"""
    off = Q.residuals(x)
    new = near(off)[0]
    off[Q.op.torch.as_tensor(tight, device=Q.op.dev)] = -1
    return new, float(off.max())


def main():
    graph, point, out = sys.argv[1:4]
    eps, eps2, theta, cap = float(E.get('EPS', '1e-4')), float(E.get('EPS2', '1e-5')), float(E.get('THETA', '100')), int(float(E.get('MAXCAND', '2.5e7')))
    T, ed = ML.load_table(graph), MG.load(graph)
    op = ML.MarkedOp(ed, T, tw=min(int(E.get('TIME_WIDTH') or 0), 0), whole=bool(E.get('WHOLE')), double=True)       # WHOLE=1: the graph is a part of the rows (search/marked_work_exact.py)
    op.park()
    torch = op.torch
    Q = Problem(op, ed, T)
    Z = np.load(point)
    assert np.array_equal(Z['key'], ed['key']), 'the point belongs to another graph'
    assert (int(Z['wide_n']) if 'wide' in Z.files else 0) == op.tw, 'TIME_WIDTH is not that of the point'
    x = Q.from_point(Z)
    r = Q.residuals(x)
    say(f'point: eta {float(Z["eta"]):.2e}; at eta = 0 the largest residual is {float(r.max()):.2e}, {FL.count(r > 1e-6)} rows above 1e-6')

    def near(r):
        th = theta * eps
        while FL.count(r > -th) > cap:
            th *= 0.7
        return where(r > -th), th
    new, th = near(r)
    say(f'{len(new)} rows with slack < {th:.2e}')
    del r
    cand, saved, good, T_ = np.zeros(0, dtype=np.int64), None, False, None
    steps, share = E.get('NEWTON', '1') != '0', float(E.get('NEWTON_MID', '0.05'))       # Newton steps end phase 2 once fewer than this share of the tight rows is undecided
    if os.path.exists(out + '.phase2.npz'):
        saved = np.load(out + '.phase2.npz')
        new, x = saved['cand'], saved['x'].copy()
    elif os.path.exists(out + '.known.npy') and steps:       # from the last part of search/marked_work_exact.py
        T_ = np.load(out + '.known.npy')
        new = np.union1d(new, T_)
        say(f'{len(T_)} rows are known to be tight')
    for rnd in range(10):
        add = np.setdiff1d(new, cand)
        if rnd and not len(add):
            break
        cand = np.union1d(cand, new)
        torch.cuda.empty_cache()
        if T_ is not None and steps:                         # the last round settled: with more rows those that were tight stay tight, so it goes on from there
            say(f'phase 2, round {rnd}: {len(cand)} rows (+{len(add)})')
            got = newton(out, Q, cand, x, T_, eps2)
            if got is not None:
                x, T_ = got
                new, off = look(Q, x, T_, near)
                say(f'phase 2, round {rnd}: tight {len(T_)}; on all rows the largest residual off the tight ones is {off / eps2:.3f} EPS2')
                good = off < -0.9 * eps2
                if good:
                    break
                continue
        o2, cols = Q.compact(cand)
        o2.row_eps = eps2
        say(f'phase 2, round {rnd}: {len(cand)} rows (+{len(add)}) x {len(cols)} columns; {torch.cuda.memory_allocated() / 1e9:.1f} GB on the card')
        y2, mu2, kw = x[cols], None, {}
        if saved is not None:
            mu2, kw = saved['mu'], dict(omega0=float(saved['omega']), it0=int(saved['it']), eta0=float(saved['eta']))
            saved = None

        def keep(y_, mu_, info):
            x_ = x.copy()
            x_[cols] = y_
            np.savez(out + '.tmp.npz', x=x_, mu=mu_, cand=cand, omega=info['omega'], it=info['iterations'], eta=info['eta'], kkt=info['kkt'])
            os.replace(out + '.tmp.npz', out + '.phase2.npz')
        def finish(y_, mu_, sl):
            tight, mid = sl < eps2 / 2, int(((sl > eps2 / 10) & (sl < 0.99 * eps2)).sum())
            if not steps or mid >= share * int(tight.sum()):
                return None
            x_ = x.copy()
            x_[cols] = y_
            return newton(out, Q, cand, x_, cand[(np.abs(sl) < 0.01 * eps2) & (mu_ > 1)], eps2)
        tol2, got = float(E.get('TOL2', '1e-9')), None
        if mu2 is not None:                                  # a saved state: perhaps the Newton steps can end it at once
            sl = (o2.b[0] - o2.A(torch.as_tensor(y2, device=o2.dev0))[0]).cpu().numpy()
            tight, mid = sl < eps2 / 2, 0
            got = finish(y2, mu2, sl)
        for t_ in sorted({max(tol2, float(t)) for t in E.get('TOL2A', '1e-4 1e-5 1e-6').split()} | {tol2}, reverse=True) if got is None else []:
            most = int(E.get('MAXIT2', '500000'))
            while True:                                      # no optimum is needed, only a point where every row is tight or has slack EPS2: look for one every CHUNK2 iterations (61 871 windows, 2026-12-30)
                r2 = pdhg.solve_operator(o2, tol=t_, max_iter=min(most, kw.get('it0', 0) + int(E.get('CHUNK2', '16000'))), y0=y2, mu0=mu2, log=lambda m: say('phase 2' + m), log_every=float(E.get('LOG_EVERY', '60')),
                                         checkpoint=keep, checkpoint_every=float(E.get('CKPT2', '900')), **kw)
                y2, mu2, kw = r2.y, r2.mu, dict(omega0=r2.omega, it0=r2.iterations, eta0=r2.eta)
                sl = (o2.b[0] - o2.A(torch.as_tensor(r2.y, device=o2.dev0))[0]).cpu().numpy()
                tight, mid = sl < eps2 / 2, int(((sl > eps2 / 10) & (sl < 0.99 * eps2)).sum())
                say(f'phase 2: {r2.iterations} iterations, KKT {r2.kkt:.2e}: {int(tight.sum())} rows tight, {mid} between, |T residual| {float(np.abs(sl[tight]).max()):.1e}')
                keep(y2, mu2, dict(omega=r2.omega, iterations=r2.iterations, eta=r2.eta, kkt=r2.kkt))
                clean, got = not mid and float(np.abs(sl[tight]).max()) < 1e-4 * eps2, None
                if not clean:
                    got = finish(y2, mu2, sl)
                    if got is not None:
                        break
                if clean or r2.kkt <= t_ or r2.iterations >= most:
                    break
            if clean or got is not None or r2.iterations >= most:
                break
        del o2
        torch.cuda.empty_cache()
        if got is not None:
            (x, T_), exactly = got, True
        else:
            x[cols] = r2.y
            T_, exactly = cand[tight], float(np.abs(sl[tight]).max()) < 1e-3 * eps2
        new, off = look(Q, x, T_, near)
        say(f'phase 2, round {rnd}: tight {len(T_)}, between {0 if got else mid}; on all rows the largest residual off the tight ones is {off / eps2:.3f} EPS2')
        good = exactly and off < -0.9 * eps2
        if not exactly:
            T_ = None                                        # the next round begins with the first-order method
        if good:
            break
    if not good:
        raise SystemExit('no point with a clean set of tight rows: the value is probably above 0')
    np.save(out + '.tight.npy', T_)
    exact(out, graph, Q, T_, x)


def solve_tight(out, A, rhs, x, nv, np_):
    """phase 3: x with A x = rhs exactly, as integers over D"""
    cols = np.unique(A.indices)
    A = A[:, cols].tocsr()
    A.sort_indices()
    with open(out + '.sys', 'wb') as fh:
        np.array([A.shape[0], A.shape[1], A.nnz, int(E.get('LOG2Q', '26'))], dtype=np.int64).tofile(fh)
        A.indptr.astype(np.int64).tofile(fh), A.indices.astype(np.int32).tofile(fh), A.data.astype(np.int64).tofile(fh), rhs.astype(np.int64).tofile(fh)
        ((cols >= nv).astype(np.uint8) + (cols >= nv + np_).astype(np.uint8)).tofile(fh)
        x[cols].astype(np.float64).tofile(fh)
    say(f'tight system: {A.shape[0]} equations, {A.shape[1]} unknowns')
    r = subprocess.run([program('tight_solve'), out + '.sys', out + '.sol', E.get('ODD', '10000')], stdout=subprocess.PIPE, text=True)
    print(r.stdout, end='', flush=True)
    if r.returncode:
        raise SystemExit('tight system not solved')
    with open(out + '.sol', 'rb') as fh:
        c = int(np.fromfile(fh, dtype=np.int64, count=1)[0])
        D = (c // 256 + 1) << c % 256                        # an odd factor times a power of 2
        num = np.fromfile(fh, dtype=np.int64)
    assert (A @ num == rhs.astype(np.int64) * D).all(), 'the solution misses an equation'
    say(f'solved exactly over {D}; largest change {np.abs(num / D - x[cols]).max():.1e}')
    X = np.rint(x * D / 16).astype(np.int64) * 16
    X[cols] = num
    return X, D


def exact(out, graph, Q, tight, x):
    op, code = Q.op, Q.op.codes
    if os.path.exists(out + '.four'):                        # of an earlier run: csrc/marked_bf.c would read it
        os.remove(out + '.four')
    X, D = solve_tight(out, *Q.rows(tight), x, Q.nv, Q.np_)
    reps, prep, psgn, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    PHI = np.where((reps[at] == prep) & ~pzero, psgn, 0).astype(np.int64) * X[Q.nv:Q.nv + Q.np_][at]
    o = Q.nv + Q.np_
    F, theta = Q.M[:, :Q.nf] @ X[o:o + Q.nf], X[o + Q.nf:Q.o_t]
    certify(out, graph, op, code, D, PHI, F, theta, Q.pairs, np.rint(-x[:Q.nv] * D).astype(np.int64), wide=X[Q.o_t:] if Q.nt else None)


def certify(out, graph, op, code, D, PHI, F, theta, pairs, h0, eta=0, rise=None, wide=None):
    """phase 4: the symmetries of phi, f and Theta, then every row in integers, at the value eta / D.  rise: give up when a potential rises by more (default D: with a good h0 that means a positive cycle; 0: never).  wide: the ties on four columns, by the columns of marked_lp.FourTies"""
    j = np.arange(len(PHI))
    m = MG.flip_map(op_table(graph))
    m = np.where(m >= 0, m, np.arange(len(m)))
    assert (PHI[m[j >> 6] * 64 + MG.FLIP64[j & 63]] == -PHI).all(), 'phi is not odd under the flip'
    loose = check_blocks(code, F)
    assert loose == int(op.missing.sum())
    x, y, mk = ML.planes(code)
    th = lambda a, b: theta[np.searchsorted(pairs, ML.pair_class(a, b))]   # noqa: E731
    assert (pairs[np.searchsorted(pairs, ML.pair_class(x, y))] == ML.pair_class(x, y)).all()
    chi = ((x >> 7) & 1) + ((y >> 7) & 1) - 1
    G = np.zeros(op.ng, dtype=np.int64)
    G[op.gi.cpu().numpy()] = D * chi + F + th(x, y) - th(y, x ^ mk) - eta
    PHI.astype(np.int64).tofile(out + '.phi'), G.tofile(out + '.gw'), h0.tofile(out + '.h0')
    (op.pre.cpu().numpy().view(np.uint32) & 0x3FFFFFFF).astype(np.uint32).tofile(out + '.pre')
    ties = {}
    if wide is not None:
        A, ties = ML.FourTies.integers(op.tw, wide)
        A.tofile(out + '.four')
        ties['wide'] = wide                                  # for search/marked_work_exact.py; the checker reads the others
    exe = MG.binary('marked_bf')
    r = subprocess.run([exe, graph, out, E.get('MAXSW', '3000'), str(D if rise is None else rise)], stdout=subprocess.PIPE, text=True)
    say(f'eta = {eta} / {D}: {r.stdout.strip()}')
    if r.returncode:
        raise SystemExit('NO CERTIFICATE: a cycle of positive weight, or not settled')
    np.savez(out + '.exact.tmp.npz', eta_num=eta, D=D, PHI=PHI.reshape(-1, 64), codes=code, F=F, theta=theta, pairs=pairs, **ties)
    os.replace(out + '.exact.tmp.npz', out + '.exact.npz')
    say(f'EXACT eta = {eta} / {D}: every one of {op.N} rows ({op.silent} silent) checked in integers; {loose} of {len(code)} blocks have an image that no row reads')


def op_table(graph):
    return ML.load_table(graph)['tab']


if __name__ == '__main__':
    main()
