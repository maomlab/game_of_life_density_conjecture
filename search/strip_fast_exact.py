"""An exact eta = 0 certificate for a table whose LP value is 0, on the symmetry-folded rows, for LPs too large for a sparse matrix (2026-12-26).

The route of search/strip_group_cert.py with EPS3 (centre LP, tight rows, exact solution on them), with other means:
  phase 1  (skipped at first if WARM is given and PHASE1=0; on X, round 38, 4 096 iterations left the candidate rows as they were) the centre LP, minimize sum max(r, -EPS) over the residuals r <= 0 at eta = 0, on all rows by the CUDA sweep of search/strip_fast_lp.py;
  phase 2  the same with EPS2 on the rows with slack < THETA EPS alone (a sparse matrix, gol_density.pdhg), to KKT TOL2A, or TOL2 if the split into tight and slack rows is not clean then; rows that its point violates or
           nearly touches join and it is solved again.  At the optimum the implicit equalities T have slack 0 and all other rows slack EPS2;
  phase 3  T as integer equations in h (vertex orbits), phi (signed orbits of (state, letter)) and f (window orbits, the smallest one of every class
           expressed by the others), solved exactly by csrc/tight_solve.cpp: free unknowns at their value rounded to 2^-LOG2Q, the others by back substitution;
  phase 4  every row checked in integers by csrc/orbit_bf.c (no cycle of positive weight at eta = 0); certificate written for the independent checker
           (search/strip_bf_implicit.py) and the Lean export.
Phases 1 to 3 are heuristics as far as the proof goes: only phase 4 counts.

ALL_PERIODS=1 (2026-12-26; TIME_WIDTH as in the LP): the coupling in time joins the columns: psi, one integer unknown per class of 3 x 3 blocks, as further columns of the window term,
Theta, one per 3 x w block up to the flip, as two more entries of a row (search/strip_time_words.py).

OFFLOAD=1: take the table off the card during phase 2 (it is done anyway when the card would not hold both).
usage: BASE_CLASSES= SKEL_CLASSES= SKEL_TABLE= EDGES=prefix WARM=point.npz (SAVE= of strip_implicit_lp.py on the same table) FORBID= python3 search/strip_fast_exact.py OUT_PREFIX
env EPS=1e-4 EPS2=1e-5 THETA=100 MAXCAND=2.5e7 N1=8192 TOL2A=1e-6 TOL2=1e-9 MAXIT2=500000 LOG2Q=26 ROUNDS=6 CKPT2=900 (OUT.phase2.npz: phase 2 goes on from there); TOL2A='1e-4 1e-5 1e-6': phase 2 looks at these KKT errors whether the split is clean
Phase 2 needs 64-bit products (slacks to 1e-9): by the 32-bit sweep it does not split cleanly (X, 400 000 iterations, 2026-12-26); EdgeOperator holds its rows in 21 bytes each."""
import os
import subprocess
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strip_implicit_lp as L                     # noqa: E402
import strip_fast_lp as FL                        # noqa: E402
import strip_implicit_cert as C                   # noqa: E402
import strip_sym as SY                            # noqa: E402
from gol_density import pdhg, strips as S         # noqa: E402

E = os.environ
T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731


def window_basis(W):
    """Integer basis of the window terms: f constant on the cosets of {1, s, v, sv}, sum 0 on every class.  Per window: the unknowns and coefficients
    (the smallest coset of a class carries minus the weighted sum of the others).  Returns (lut, n, ptr, col, val, coset leader per unknown)."""
    W = np.asarray(W, dtype=np.int64)
    let = np.array([S.window_letters(int(w)) for w in W], dtype=np.int64)
    lut = np.full(1 << 18, -1, dtype=np.int64)
    lut[(let[:, 0] << 12) | (let[:, 1] << 6) | let[:, 2]] = np.arange(len(W))
    perm = lambda t: lut[(t[let[:, 0]] << 12) | (t[let[:, 1]] << 6) | t[let[:, 2]]]   # noqa: E731
    s, v = perm(np.array([SY.swap_col(d) for d in range(64)])), perm(np.array([SY.flip_col(d) for d in range(64)]))
    from gol_density import pairwin
    pos = np.full(pairwin.NCODES, -1, dtype=np.int64)
    pos[W] = np.arange(len(W))
    gens = [pos[T[W]] for T in S.symmetry_tables(['rot', 'flip'])] + [s, v]
    coset, cls = np.minimum.reduce([np.arange(len(W)), s, v, s[v]]), np.arange(len(W))
    while True:
        new = np.minimum.reduce([cls] + [cls[g] for g in gens])
        if (new == cls).all():
            break
        cls = new
    reps, cnt = np.unique(coset, return_counts=True)
    order = np.lexsort((reps, cnt, cls[reps]))
    reps, cnt = reps[order], cnt[order]
    first = np.concatenate([[True], cls[reps][1:] != cls[reps][:-1]])
    unk = np.full(len(W), -1, dtype=np.int64)                      # per coset leader its unknown, -1: the dependent one
    unk[reps[~first]] = np.arange(int((~first).sum()))
    small = dict(zip(cls[reps[first]].tolist(), zip(reps[first].tolist(), cnt[first].tolist())))
    byc = {}
    for r, n in zip(reps[~first].tolist(), cnt[~first].tolist()):
        byc.setdefault(int(cls[r]), []).append((int(unk[r]), n))
    ptr, col, val = [0], [], []
    for w in range(len(W)):
        q = int(coset[w])
        if unk[q] >= 0:
            col.append(int(unk[q])), val.append(1)
        else:
            sz = small[int(cls[w])][1]
            for u, n in byc.get(int(cls[w]), []):
                assert n % sz == 0
                col.append(u), val.append(-(n // sz))
        ptr.append(len(col))
    return lut, int((~first).sum()), np.array(ptr), np.array(col, dtype=np.int64), np.array(val, dtype=np.int64), reps[~first]


def time_columns(W, fp, fc, fv, nf):
    """ALL_PERIODS=1: psi(block of x) - psi(block of F(x)) as columns nf, nf + 1, ... of the window term.  Returns (their number, ptr, col, val of all, psi class of the 512 blocks)."""
    import scipy.sparse as sp
    from time_coupling_tori import CL
    let = np.array([S.window_letters(int(w)) for w in W], dtype=np.int64)
    x, y = ((let[:, 0] >> t & 7) | (let[:, 1] >> t & 7) << 3 | (let[:, 2] >> t & 7) << 6 for t in (0, 3))
    n, i, one = int(CL.max()) + 1, np.arange(len(W)), np.ones(len(W), dtype=np.int64)
    G = sp.coo_matrix((np.concatenate([one, -one]), (np.concatenate([i, i]), np.concatenate([CL[x], CL[y]]))), shape=(len(W), n)).tocsr()
    G.eliminate_zeros()
    M = sp.hstack([sp.csr_matrix((fv, fc, fp), shape=(len(W), nf)), G]).tocsr()
    return n, M.indptr.astype(np.int64), M.indices.astype(np.int64), M.data.astype(np.int64), np.asarray(CL)


def main():
    out = sys.argv[1]
    eps, eps2, theta = float(E.get('EPS', '1e-4')), float(E.get('EPS2', '1e-5')), float(E.get('THETA', '100'))
    n1, tol2, maxit2, lq = int(E.get('N1', '8192')), float(E.get('TOL2', '1e-9')), int(E.get('MAXIT2', '500000')), int(E.get('LOG2Q', '26'))
    W = L.read_classes(E['BASE_CLASSES'])
    tab = L.skeleton(W, 1)
    K = tab.shape[0]
    ed = L.edges(W, tab, E['EDGES'])
    nv, ne = len(ed['key']), len(ed['c'])
    say(f'{len(W)} windows, K {K}, {nv} vertex orbits, {ne} rows')
    op = FL.FastOp(ed, tab, W, parked=True)
    torch = op.torch
    # ---- the columns as phase 2 and 3 see them: h, phi (the reduced ones of the LP), f (integer basis)
    lut, nf0, fp, fc, fv, frep = window_basis(W)
    npsi, nf, nt, tw = 0, nf0, op.nt, op.tw
    if SY.ALL_PERIODS:
        npsi, fp, fc, fv, _ = time_columns(W, fp, fc, fv, nf0)
        nf = nf0 + npsi
    if nt:                                                         # Theta: columns after those of the window term
        import strip_time_words
        hx, hy = strip_time_words.history(tab, ed['key'], tw)
        tat = np.concatenate([op.tat.cpu().numpy().astype(np.int64), np.full(8, -1)])      # the last 8: vertices too close to the start
        say(f'coupling in time: psi on {npsi} classes of 3 x 3 blocks, Theta on {nt} blocks of 3 x {tw} cells')

    def time_entries(v, c):
        """The columns of Theta that the rows (v, c) add and take away (0 where there is none or both are the same), and whether they do."""
        i, j = tat[8 * hx[v] + (c & 7)], tat[8 * hy[v] + (c >> 3)]
        assert ((i < 0) == (j < 0)).all()
        one = (i != j).astype(np.int64)
        return np.maximum(i, 0), np.maximum(j, 0), one
    key = ed['key'].astype(np.int64)
    a, b, k, q = key >> 56, (key >> 50) & 63, (key >> 25) & 0x1FFFFFF, key & 0x1FFFFFF
    TOP, BOT = S._topbot()
    TB = np.array([SY.flip_pair(int(g)) for g in BOT], dtype=np.int64)
    TOP = np.asarray(TOP, dtype=np.int64)
    pi, ps = op.pi.cpu().numpy().astype(np.int64), op.ps.cpu().numpy().astype(np.int64)
    np_ = op.np_
    first = np.concatenate([[0], np.cumsum(ed['deg'], dtype=np.int64)])
    chi = np.array([((x >> 1) & 1) + ((x >> 4) & 1) - 1 for x in range(64)], dtype=np.int64)

    def rows(e):
        """The rows e as an integer matrix over (h, phi, f), and b: A x <= b at eta = 0."""
        import scipy.sparse as sp
        v = np.searchsorted(first, e, side='right') - 1
        c, d = ed['c'][e].astype(np.int64), ed['dst'][e].astype(np.int64)
        i = np.arange(len(e))
        jp, jq = k[v] * 16 + TOP[c], q[v] * 16 + TB[c]
        w = lut[(a[v] << 12) | (b[v] << 6) | c]
        n = fp[w + 1] - fp[w]
        at = np.repeat(fp[w] - np.concatenate([[0], np.cumsum(n)[:-1]]), n) + np.arange(int(n.sum()))
        R = np.concatenate([i, i, i, i, np.repeat(i, n)])
        J = np.concatenate([d, v, nv + pi[jp], nv + pi[jq], nv + np_ + fc[at]])
        X = np.concatenate([np.ones(len(e), np.int64), -np.ones(len(e), np.int64), ps[jp], ps[jq], fv[at]])
        if nt:
            tx, ty, one = time_entries(v, c)
            R, J, X = np.concatenate([R, i, i]), np.concatenate([J, nv + np_ + nf + tx, nv + np_ + nf + ty]), np.concatenate([X, one, -one])
        A = sp.coo_matrix((X, (R, J)), shape=(len(e), nv + np_ + nf + nt)).tocsr()     # sums duplicates
        A.eliminate_zeros()
        return A, -chi[b[v]]

    def compact(e):
        """The same rows as an EdgeOperator, and the columns (h, phi) it has among all."""
        import scipy.sparse as sp
        v = np.searchsorted(first, e, side='right') - 1
        c, d = ed['c'][e].astype(np.int64), ed['dst'][e].astype(np.int64)
        jp, jq, w = k[v] * 16 + TOP[c], q[v] * 16 + TB[c], lut[(a[v] << 12) | (b[v] << 6) | c]
        uh, up = np.zeros(nv, dtype=bool), np.zeros(np_, dtype=bool)
        uh[v[v != d]] = uh[d[v != d]] = True
        for j in (jp, jq):
            up[pi[j][ps[j] != 0]] = True
        ih, ip = np.cumsum(uh) - 1, np.cumsum(up) - 1
        z = lambda i: np.maximum(i, 0)                       # columns with coefficient 0  # noqa: E731
        return EdgeOperator(z(ih[v]), z(ih[d]), z(ip[pi[jp]]), ps[jp], z(ip[pi[jq]]), ps[jq], w, sp.csr_matrix((fv, fc, fp), shape=(len(W), nf)), -chi[b[v]], int(uh.sum()), int(up.sum()),
                            time=(*time_entries(v, c), nt) if nt else None), \
            np.concatenate([np.flatnonzero(uh), nv + np.flatnonzero(up), nv + np_ + np.arange(nf + nt)])

    def to_lp(x):
        """A point (h, phi, f) as the unscaled column vector of the sweep: u = f on the cosets is a preimage of f."""
        y = np.zeros(op.nv)
        y[1:1 + nv + np_] = x[:nv + np_]
        fw, o = np.zeros(len(W)), nv + np_
        np.add.at(fw, np.repeat(np.arange(len(W)), np.diff(fp)), np.where(fc < nf0, fv * x[o:][fc], 0))
        big = (op.pv.cpu().numpy() > 0) & (op.pc.cpu().numpy() < op.nu - npsi)
        r, c = op.pr.cpu().numpy()[big], op.pc.cpu().numpy()[big]
        n, d = np.zeros(op.nu), np.zeros(op.nu)
        np.add.at(n, c, fw[r]), np.add.at(d, c, 1)
        y[op.o_u:op.o_u + op.nu] = n / np.maximum(d, 1)
        if npsi:
            y[op.o_u + op.nu - npsi:op.o_u + op.nu] = x[o + nf0:o + nf]
        if nt:
            y[op.o_t:] = x[o + nf:]
        return y

    def window_part(fw, psi):
        """The unknowns of the window term (f, psi) from its values on the windows."""
        g = np.zeros(len(W))
        np.add.at(g, np.repeat(np.arange(len(W)), np.diff(fp)), np.where(fc >= nf0, fv * np.concatenate([np.zeros(nf0), psi])[fc], 0))
        return np.concatenate([(fw - g)[frep], psi])
    # ---- phase 1
    y0 = None
    if E.get('WARM'):
        z = np.load(E['WARM'])
        assert (z['key'] == ed['key']).all() and (z['W'] == W).all(), 'WARM is a point of another table'
        x = np.concatenate([z['h'].astype(np.float64), np.zeros(np_), window_part(z['f'].astype(np.float64), (z['u'][len(z['u']) - npsi:].astype(np.float64) if npsi else np.zeros(0))), np.zeros(nt)])
        if nt:
            assert int(z['theta_n']) == tw and (z['theta_id'] == op.tid).all(), 'WARM has another coupling in time'
            x[len(x) - nt:] = z['theta']
        x[nv + pi[ps != 0]] = (z['phi'].ravel() * ps)[ps != 0]
        y0 = to_lp(x)
        r = op.residuals(y0)
        say(f'WARM: eta {float(z["eta"]):.2e}; at eta = 0 the largest residual is {float(r.max()):.2e}, {FL.count(r > 1e-6)} rows above 1e-6, {FL.count(r > -theta * eps)} with slack < {theta:g} EPS')
        del r
    cap = int(float(E.get('MAXCAND', '2.5e7')))

    def near(r):
        """The rows with slack < THETA EPS, at most MAXCAND of them (those with the least slack); the threshold used."""
        th = theta * eps
        while FL.count(r > -th) > cap:
            th *= 0.7
        return torch.nonzero(r > -th).ravel().cpu().numpy(), th
    mu0, om, it, cand = None, float(E.get('OMEGA1', '1')), 0, np.zeros(0, dtype=np.int64)
    for big_round in range(int(E.get('ROUNDS', '6'))):
        if big_round == 0 and y0 is not None and not int(E.get('PHASE1', '0')):       # the warm point's nearly tight rows are enough to start phase 2
            r = op.residuals(y0)
            new, th = near(r)
            say(f'phase 1 skipped; {len(new)} rows with slack < {th / eps:.3g} EPS at the warm point')
            del r
        else:
            op.unpark()
            op.s.fill_(1), op.dc.fill_(1)
            res = FL.solve(op, tol=1e-9, max_iter=it + n1, y0=y0, mu0=mu0, omega0=om, it0=it, eps=eps, log=lambda m: print(m, flush=True), log_every=float(E.get('LOG_EVERY', '60')))
            y0, mu0, om, it = res.y, res.mu, res.omega, res.iterations
            r = op.residuals(y0)
            new, th = near(r)
            say(f'phase 1: {it} iterations, KKT {res.kkt:.2e}, omega {om:.1e}; {len(new)} rows with slack < {th / eps:.3g} EPS, largest residual {float(r.max()):.1e}')
        # ---- phase 2 with row generation
        fw = op.window_terms(y0).cpu().numpy()
        x = np.concatenate([y0[1:1 + nv + np_], window_part(fw, y0[op.o_u + op.nu - npsi:op.o_u + op.nu]), y0[op.o_t:op.o_t + nt]])
        good, saved = False, None
        if big_round == 0 and os.path.exists(out + '.phase2.npz'):               # a phase 2 that was cut off
            saved = np.load(out + '.phase2.npz')
            new, x = saved['cand'], saved['x'].copy()
        for rnd in range(8):
            add = np.setdiff1d(new, cand)
            if rnd and not len(add):
                break
            cand = np.union1d(cand, new)
            room = torch.cuda.get_device_properties(op.dev).total_memory * 0.94 - torch.cuda.memory_allocated(op.dev)
            away = bool(int(E.get('OFFLOAD', '0'))) or (170 if nt else 150) * len(cand) + 120 * min(nv + np_, 4 * len(cand)) > room       # the table off the card during phase 2; it is built again after it
            if away:
                op = None
                torch.cuda.empty_cache()
            o2, cols = compact(cand)
            say(f'phase 2, round {rnd}: {len(cand)} rows x {len(cols)} columns; {torch.cuda.memory_allocated() / 1e9:.1f} GB on the card{", the table is not" if away else ""}')
            o2.row_eps = eps2
            y2, mu2, kw = x[cols], None, {}
            if saved is not None:
                mu2, kw = saved['mu'], dict(omega0=float(saved['omega']), it0=int(saved['it']), eta0=float(saved['eta']))
                say(f'phase 2 goes on from iteration {kw["it0"]}')
                saved = None

            def keep(y_, mu_, info):
                x_ = x.copy()
                x_[cols] = y_
                np.savez(out + '.tmp.npz', x=x_, mu=mu_, cand=cand, omega=info['omega'], it=info['iterations'], eta=info['eta'], kkt=info['kkt'])
                os.replace(out + '.tmp.npz', out + '.phase2.npz')
            for t_ in sorted({max(tol2, float(t)) for t in E.get('TOL2A', '1e-4 1e-5 1e-6').split()} | {tol2}, reverse=True):       # the dual's last digits do not matter once the split into tight and slack is clean
                r2 = pdhg.solve_operator(o2, tol=t_, max_iter=maxit2, y0=y2, mu0=mu2, log=lambda m: say('phase 2' + m), log_every=float(E.get('LOG_EVERY', '120')), checkpoint=keep, checkpoint_every=float(E.get('CKPT2', '900')), **kw)
                y2, mu2, kw = r2.y, r2.mu, dict(omega0=r2.omega, it0=r2.iterations, eta0=r2.eta)
                sl = (o2.b[0] - o2.A(torch.as_tensor(r2.y, device=o2.dev0))[0]).cpu().numpy()
                T_ = sl < eps2 / 2
                say(f'phase 2: {r2.iterations} iterations, KKT {r2.kkt:.2e}: {int(T_.sum())} rows tight, {int(((sl > eps2 / 10) & (sl < 0.99 * eps2)).sum())} between, |T residual| {float(np.abs(sl[T_]).max()):.1e}')
                keep(y2, mu2, dict(omega=r2.omega, iterations=r2.iterations, eta=r2.eta, kkt=r2.kkt))
                if not ((sl > eps2 / 10) & (sl < 0.99 * eps2)).any() and float(np.abs(sl[sl < eps2 / 2]).max()) < 1e-4 * eps2:
                    break
            del o2, mu2
            if away:
                torch.cuda.empty_cache()
                op = FL.FastOp(ed, tab, W, parked=True)
            x[cols] = r2.y
            tight = cand[sl < eps2 / 2]
            r = op.residuals(to_lp(x))
            off = r.clone()
            off[torch.as_tensor(tight, device=op.dev)] = -1
            say(f'phase 2, round {rnd}: {r2.iterations} iterations, KKT {r2.kkt:.2e} on {len(cand)} rows (+{len(add)}) x {len(cols)} columns; T {len(tight)} rows, '
                f'between {int(((sl > eps2 / 10) & (sl < 0.99 * eps2)).sum())}; on all rows: |T residual| {float(np.abs(sl[sl < eps2 / 2]).max()):.1e}, largest residual off T {float(off.max()) / eps2:.3f} EPS2')
            good = r2.kkt <= 1e-4 and float(np.abs(sl[sl < eps2 / 2]).max()) < 1e-3 * eps2 and float(off.max()) < -0.9 * eps2
            new, th = near(r)
            del r, off
            if good:
                break
        np.savez(out + '.center.npz', x=x, tight=tight, cand=cand, nv=nv, np_=np_, nf=nf, y=y0, mu=mu0 if mu0 is not None else 0, omega=om, it=it, good=good)
        if good:
            break
    if not good:
        raise SystemExit('no point with a clean tight set: the value is probably above 0')
    exact(out, W, tab, rows, tight, x, nv, np_, fp, fc, fv, prep_phi(op), lq, ed, nf0=nf0, nf=nf, time=(op.tid, tw, hx, hy) if nt else None)


class EdgeOperator(pdhg.SparseOperator):
    """The rows h[dst] - h[src] + s1 phi[p1] + s2 phi[p2] + (M f)[w] <= b in 64 bits from 21 bytes a row (2026-12-26), the same matrix as rows() gives (about 100 bytes a row as a sparse one).
    Columns h, phi, f; M: windows x f, a small integer csr matrix.
    time = (i, j, one, n): n further columns at the end, of which a row adds number i and takes away number j where one is 1 (10 bytes more a row).
    more = [(i, s), ...]: with time, further entries s (-1, 0, 1) in the column i of these."""

    def __init__(self, src, dst, p1, s1, p2, s2, w, M, b, nh, nphi, device='cuda:0', time=None, more=()):
        torch = pdhg._torch()
        self.torch, self.dtype, self.dev0, self.devices = torch, torch.float64, device, [device]
        T = lambda x, t: torch.as_tensor(np.asarray(x), device=device).to(t)   # noqa: E731
        s1, s2, same = np.array(s1, dtype=np.int8), np.array(s2, dtype=np.int8), np.asarray(p1) == np.asarray(p2)
        s1[same] += s2[same]                                 # one entry a column
        s2[same] = 0
        self.N, self.nh, self.nphi, self.nf = len(src), nh, nphi, M.shape[1]
        self.nt = time[3] if time else 0
        self.nv = nh + nphi + self.nf + self.nt
        self.s0 = T(np.asarray(src) != np.asarray(dst), torch.int8)
        self.cols = [(T(dst, torch.int32), self.s0, 1), (T(src, torch.int32), self.s0, -1), (T(np.asarray(p1) + nh, torch.int32), T(s1, torch.int8), 1), (T(np.asarray(p2) + nh, torch.int32), T(s2, torch.int8), 1)]
        if time:
            one = T(time[2], torch.int8)
            self.cols += [(T(np.asarray(time[0]) + nh + nphi + self.nf, torch.int32), one, 1), (T(np.asarray(time[1]) + nh + nphi + self.nf, torch.int32), one, -1)]
        self.cols += [(T(np.asarray(i) + nh + nphi + self.nf, torch.int32), T(s, torch.int8), 1) for i, s in more]
        self.w = T(w, torch.int32)
        M = M.tocoo()
        self.nw, self.mr, self.mc, self.mv = M.shape[0], T(M.row, torch.int64), T(M.col, torch.int64), T(M.data, torch.float64)
        self.shards = [dict(dev=device, a=0, b=self.N)]
        self.b, self.c0 = [T(b, torch.float64)], torch.zeros(self.nv, dtype=torch.float64, device=device)
        self.reset_scaling()

    def A(self, y):
        t, f = self.torch, y[self.nh + self.nphi:]
        out = t.zeros(self.nw, dtype=t.float64, device=self.dev0).index_add_(0, self.mr, self.mv * f[self.mc]).index_select(0, self.w)
        for c, s, g in self.cols:
            out.addcmul_(y.index_select(0, c), s, value=g)
        return [out]

    def AT(self, mu):
        t, mu = self.torch, mu[0]
        out = t.zeros(self.nv, dtype=t.float64, device=self.dev0)
        for c, s, g in self.cols:
            out.index_add_(0, c, mu * s, alpha=g)
        m = t.zeros(self.nw, dtype=t.float64, device=self.dev0).index_add_(0, self.w, mu)
        out[self.nh + self.nphi:].index_add_(0, self.mc, self.mv * m[self.mr])       # M has no entry in the columns of time
        return out

    def _abs_stats(self, power):
        t, dr, dc = self.torch, self.dr[0], self.dc
        inf, z = np.isinf(power), lambda n: t.zeros(n, dtype=t.float64, device=self.dev0)

        def put(out, i, v):
            return out.scatter_reduce_(0, i.long(), v, reduce='amax') if inf else out.index_add_(0, i, v ** power)
        row, col, o = None, z(self.nv), self.nh + self.nphi
        row = put(z(self.nw), self.mr, self.mv.abs() * dc[o:][self.mc]).index_select(0, self.w)      # without dr: the sum of (|v| dc)^power
        for c, s, _ in self.cols:
            v = dc.index_select(0, c) * s.abs()
            row = t.maximum(row, v) if inf else row.add_(v ** power)
            put(col, c, v * dr)
        d = put(z(self.nw), self.w, dr)                      # of a window over its rows: the largest dr, or the sum of dr^power
        v = self.mv.abs() * dc[o:][self.mc]
        if inf:
            col[o:].scatter_reduce_(0, self.mc, v * d[self.mr], reduce='amax')
        else:
            col[o:].index_add_(0, self.mc, v ** power * d[self.mr])
        return [row * (dr if inf else dr ** power)], col


def prep_phi(op):
    reps, prep, psgn, pzero = op.full
    at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
    return at, np.where((reps[at] == prep) & ~pzero, psgn, 0).astype(np.int64)


def exact(out, W, tab, rows, tight, x, nv, np_, fp, fc, fv, ph, lq, ed, nf0, nf, time=None):
    """Phases 3 and 4."""
    A, rhs = rows(tight)
    cols = np.unique(A.indices)
    A = A[:, cols].tocsr()
    A.sort_indices()
    f = out + '.sys'
    with open(f, 'wb') as fh:                                       # rows, columns, nonzeros; ptr, col, val, rhs; class of a column (0 h, 1 phi, 2 f); its value
        np.array([A.shape[0], A.shape[1], A.nnz, lq], dtype=np.int64).tofile(fh)
        A.indptr.astype(np.int64).tofile(fh), A.indices.astype(np.int32).tofile(fh), A.data.astype(np.int64).tofile(fh), rhs.astype(np.int64).tofile(fh)
        ((cols >= nv).astype(np.uint8) + (cols >= nv + np_).astype(np.uint8)).tofile(fh)
        x[cols].astype(np.float64).tofile(fh)
    say(f'tight system: {A.shape[0]} equations, {A.shape[1]} unknowns ({int((cols < nv).sum())} h, {int(((cols >= nv) & (cols < nv + np_)).sum())} phi, {int((cols >= nv + np_).sum())} f)')
    exe = os.path.join(FL.ROOT, 'bin', 'tight_solve')
    src = os.path.join(FL.ROOT, 'csrc', 'tight_solve.cpp')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(['g++', '-O3', '-std=c++17', '-march=x86-64-v3', '-o', exe, src], check=True)
    r = subprocess.run([exe, f, out + '.sol'], stdout=subprocess.PIPE, text=True)
    print(r.stdout, end='', flush=True)
    if r.returncode:
        raise SystemExit('tight system not solved')
    with open(out + '.sol', 'rb') as fh:
        D = 1 << int(np.fromfile(fh, dtype=np.int64, count=1)[0])
        num = np.fromfile(fh, dtype=np.int64)
    assert (A @ num == rhs.astype(np.int64) * D).all(), 'the solution misses an equation'
    X = np.rint(x * D / 16).astype(np.int64) * 16                  # everything else: rounded, f to multiples of 16 (the sums over a class divide)
    chg = np.abs(num / D - x[cols])
    say(f'solved exactly over 2^{int(np.log2(D))}; largest change {chg.max():.1e}')
    X[cols] = num
    K = tab.shape[0]
    at, sg = ph
    PHI = sg * X[nv:nv + np_][at]
    F, G = np.zeros(len(W), dtype=np.int64), np.zeros(len(W), dtype=np.int64)      # over the dihedral group, in time
    at_, val_ = np.repeat(np.arange(len(W)), np.diff(fp)), fv * X[nv + np_:][fc]
    np.add.at(F, at_, np.where(fc < nf0, val_, 0)), np.add.at(G, at_, np.where(fc >= nf0, val_, 0))
    # ---- phase 4: symmetries of phi and of the window term, zero sums, and every row in integers
    ss, sv = L.phi_space(tab)[:2]
    gs, gf = np.array([SY.swap_pair(g) for g in range(16)]), np.array([SY.flip_pair(g) for g in range(16)])
    P2 = PHI.reshape(K, 16)
    assert (P2[ss][:, gs] == P2).all() and (P2[sv][:, gf] == -P2).all()
    idx, F2, err = C.integer_window_term(W, F / D, D)              # checks the invariance and the zero sums again; F must come back unchanged
    if not (F2 == F).all():
        chk = C_window_check(W, F)
        assert chk, 'the window term is not a sum of coboundaries'
    chi = np.array([((m >> 1) & 1) + ((m >> 4) & 1) - 1 for m in range(64)], dtype=np.int64)
    WX = np.zeros(1 << 18, dtype=np.int64)
    WX[idx] = D * chi[(idx >> 6) & 63] + F + G
    psi, theta = None, None
    if SY.ALL_PERIODS:                                             # psi and Theta again as functions of all blocks, not taken from the matrix
        from time_coupling_tori import CL
        psi = X[nv + np_ + nf0:nv + np_ + nf][CL]
        assert (integer_time(W, psi) == G).all()
    if time is not None:
        import strip_time_words
        tid, tw, hx, hy = time
        theta = strip_time_words.blocks(X[nv + np_ + nf:], tid, tw)
        np.concatenate([[8 ** tw], (hx.astype(np.int64) << 32) | hy, theta, np.zeros(8, dtype=np.int64)]).astype(np.int64).tofile(out + '.time')
        E['TIME_TERM'] = out + '.time'
    PHI.astype(np.int64).tofile(out + '.phi'), WX.tofile(out + '.wx')
    np.rint(-x[:nv] * D).astype(np.int64).tofile(out + '.h0')
    r = subprocess.run([L.binary('orbit_bf'), E['EDGES'], out + '.phi', out + '.wx', out + '.h0', E.get('MAXSW', '3000'), out + '.h', str(D)], stdout=subprocess.PIPE, text=True)
    say(f'eta = 0: {r.stdout.strip()}')
    if r.returncode:
        raise SystemExit('NO CERTIFICATE: a cycle of positive weight, or not settled')
    from fractions import Fraction
    C.write_xd(out + '.bound.npz', W, PHI, F, D, Fraction(0), 1, psi, theta)
    np.savez_compressed(out + '.exact.npz', eta_num=0, D=D, PHI=PHI, F=F + G, W=W)
    say(f'EXACT eta = 0{", all periods" if SY.ALL_PERIODS else ""}: density <= 1/2 on the {len(W)} windows; every one of {len(ed["c"])} edge orbits checked in integers')


def integer_time(W, psi):
    """psi(block of x) - psi(block of F(x)) on the windows."""
    let = np.array([S.window_letters(int(w)) for w in W], dtype=np.int64)
    x, y = ((let[:, 0] >> t & 7) | (let[:, 1] >> t & 7) << 3 | (let[:, 2] >> t & 7) << 6 for t in (0, 3))
    return psi[x] - psi[y]


def C_window_check(W, F):
    """F invariant under swap and flip, sum 0 on every dihedral orbit."""
    let = np.array([S.window_letters(int(w)) for w in W], dtype=np.int64)
    lut = np.full(1 << 18, -1, dtype=np.int64)
    lut[(let[:, 0] << 12) | (let[:, 1] << 6) | let[:, 2]] = np.arange(len(W))
    perm = lambda t: lut[(t[let[:, 0]] << 12) | (t[let[:, 1]] << 6) | t[let[:, 2]]]   # noqa: E731
    s, v = perm(np.array([SY.swap_col(d) for d in range(64)])), perm(np.array([SY.flip_col(d) for d in range(64)]))
    pos = np.full(int(max(W)) + 1, -1, dtype=np.int64)
    pos[W] = np.arange(len(W))
    c = np.arange(len(W))
    while True:
        n = np.minimum.reduce([c] + [c[pos[T[W]]] for T in S.symmetry_tables(['rot', 'flip'])])
        if (n == c).all():
            break
        c = n
    tot = np.zeros(len(W), dtype=np.int64)
    np.add.at(tot, c, F)
    return bool((tot == 0).all() and (F[s] == F).all() and (F[v] == F).all())


if __name__ == '__main__':
    main()
