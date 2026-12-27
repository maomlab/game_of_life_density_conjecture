"""The least eta of a coupled strip certificate on a large window set, without a sparse matrix (2026-12-24).

Same LP as search/strip_coupled_eta.py with COUPLE=rot,flip and SYM=1 (window coupling, all symmetries folded), but the
rows are generated in compressed form by csrc/implicit_orbits.c (one row per edge orbit) and the operator is a handful of
gathers and scatter-adds on the GPU (about 20 bytes of indices per row).  Made for all 3 103 classes at depth 4
(about 1.5e9 rows).

Unknowns: eta; h per vertex orbit; phi per signed orbit of (state, letter); and the window term f(w) itself instead of
g_rot, g_flip: sums of coboundaries g(Tw) - g(w), T in {rot, flip}, are exactly the f with sum 0 on every orbit of the
dihedral group, and an optimal f may be taken invariant under the vertical flip and the generation swap.  So f = P u with u
free on the cosets and P the projection to weighted mean 0 on each class.
The bottom row pair is read upside down: its state q is that of the flipped word, and phi is odd under the flip.
Row of an edge (a, b, p, q) -c-> t:  h(t) - h(s) + phi(p, TOP c) + phi(q, flip(BOT c)) + f(abc) - eta <= -chi(b).
EXT=1 prunes with the exact automata "a row above exists" (top pair) and "a row below exists" (bottom pair): the limit of
the pruning D_w of FORBID=w.  They only prune; phi keeps the skeleton's states.

usage: BASE_CLASSES= SKEL_CLASSES= FORBID=w [SKEL2_CLASSES= SKEL2_DEPTH=1] [TOL=1e-6] [MAXIT=300000] [DTYPE=f4|f8] [CKPT=x.npz] [CKPT_EVERY=1800] [LOG2CAP=28]
       [FAST=1 (one GPU, the lean CUDA sweep of search/strip_fast_lp.py)] [SKEL_TABLE=x.npz (explicit automaton, search/strip_split.py)] [WARM_EDGES=prefix WARM_MU=ckpt.npz (start from the primal and dual point over which SKEL_TABLE was split)] [SAVE=x.npz] [WARM=point.npz:DEPTH (a SAVE= point of a smaller depth, same FORBID)] [EDGES=prefix (kept)] [LOG_EVERY=300] [OMEGA0= OMEGA_MIN= (primal weight: start, floor)]
       python3 search/strip_implicit_lp.py DEPTH"""
import json
import math
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, 'src'), os.path.join(ROOT, 'search')]
from gol_density import pairwin, pdhg  # noqa: E402
from gol_density import strips as S  # noqa: E402
import strip_sym as SY  # noqa: E402
import strip_time_words  # noqa: E402

T0 = time.time()
say = lambda m: print(f'{m} ({time.time() - T0:.0f}s)', flush=True)   # noqa: E731


def binary(name='implicit_orbits', shared=False):
    exe = os.path.join(ROOT, 'bin', f'lib{name}.so' if shared else name)
    src = os.path.join(ROOT, 'csrc', name + '.c')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        os.makedirs(os.path.dirname(exe), exist_ok=True)
        tmp = f'{exe}.{os.getpid()}'
        subprocess.run(['gcc', '-O3', '-march=x86-64-v3', '-fopenmp', *(['-shared', '-fPIC'] if shared else []), '-o', tmp, src], check=True)
        os.replace(tmp, exe)
    return exe


def one_row_automaton():
    """The exact automaton "a row above exists" over all admissible windows (csrc/ext_rows.c), minimized."""
    from strip_forbid import _adml
    with tempfile.TemporaryDirectory() as td:
        f, g = os.path.join(td, 'wl'), os.path.join(td, 'u')
        _adml().reshape(-1).astype(np.uint8).tofile(f)
        subprocess.run([binary('ext_rows'), f, '1', g, '1000000'], check=True, stdout=subprocess.DEVNULL)
        T = np.fromfile(g, dtype=np.int32)[1:].reshape(-1, 16).astype(np.int64)
    n = len(T)
    TT = np.vstack([np.where(T < 0, n, T), np.full((1, 16), n)])
    part, k = np.zeros(n + 1, dtype=np.int64), 2             # Moore refinement; exact: np.unique on (part, image) pairs
    part[n] = 1
    while True:
        new = part.copy()
        for g_ in range(16):
            _, new = np.unique(new * (n + 2) + part[TT[:, g_]], return_inverse=True)
        k2 = int(new.max()) + 1
        part = new
        if k2 == k:
            break
        k = k2
    rep = np.full(k, -1, dtype=np.int64)
    rep[part[::-1]] = np.arange(n + 1)[::-1]
    num = np.full(k, -1, dtype=np.int64)
    live = np.flatnonzero(np.arange(k) != part[n])
    live = np.concatenate([[part[0]], live[live != part[0]]])     # the start state is number 0
    num[live] = np.arange(len(live))
    return num[part[TT[rep[live]]]]


def product_table(T1, T2):
    """Reachable product of two automata: (table, first component per state)."""
    T1, T2 = np.asarray(T1, dtype=np.int64), np.asarray(T2, dtype=np.int64)      # the keys pass 2^31
    n2 = T2.shape[0]
    seen, front, trans = np.array([0], dtype=np.int64), np.array([0], dtype=np.int64), []
    keys = [seen]
    while len(front):
        a, b = T1[front // n2], T2[front % n2]
        nx = np.where((a >= 0) & (b >= 0), a * n2 + b, -1)
        trans.append(nx)
        q = np.unique(nx)
        q = q[q >= 0]
        front = q[~np.isin(q, seen, assume_unique=True)]
        seen = np.union1d(seen, front)
        keys.append(front)
    keys, trans = np.concatenate(keys), np.concatenate(trans)
    order = np.argsort(keys)
    at = np.searchsorted(keys[order], np.maximum(trans, 0))
    P, k = np.where(trans >= 0, order[np.minimum(at, len(keys) - 1)], -1), keys // n2
    a, b, ok = T1[k], T2[keys % n2], P >= 0
    assert (ok == ((a >= 0) & (b >= 0))).all() and (keys[P[ok]] == (a * n2 + b)[ok]).all()
    return P, k


def all_period_windows():
    """The windows of pairs (x, F(x)) without F(F(x)) = x (search/strip_time_lp.py), as codes of gol_density.pairwin."""
    from strip_time_lp import windows
    ok = windows('all')[0].ravel()
    q = np.arange(1 << 18)
    let = [sum((((q >> pairwin.bit_index(i, r, t)) & 1) << ((r + 1) + 3 * t)) for r in (-1, 0, 1) for t in (0, 1)) for i in (-1, 0, 1)]
    return np.flatnonzero(ok[(let[0] << 12) | (let[1] << 6) | let[2]])


def read_classes(f):
    if SY.ALL_PERIODS:
        W = all_period_windows()
        if os.environ.get('SECTOR'):                       # SECTOR=codes.npy: only these windows (a test of the method on a part, 2026-12-26)
            W = np.intersect1d(W, np.load(os.environ['SECTOR']))
        return W
    adm = np.flatnonzero(pairwin.admissible_table())
    return np.intersect1d(pairwin.class_members([int(r) for r in json.load(open(f))]), adm)


def marks_of(W):
    """1 for the windows outside the class set of MARKS=classes.json (search/strip_marked.py); 0 without MARKS."""
    if not os.environ.get('MARKS'):
        return np.zeros(len(W), dtype=np.int64)
    return (~np.isin(np.asarray(W), read_classes(os.environ['MARKS']))).astype(np.int64)


def skeleton(W, depth):
    if os.environ.get('SKEL_TABLE'):                       # an explicit automaton (search/strip_split.py): any table is sound
        return np.load(os.environ['SKEL_TABLE'])['tab'].astype(np.int64)
    if os.environ.get('MARKS'):
        import strip_marked
        assert not os.environ.get('SKEL2_CLASSES') and not os.environ.get('COST_CLASSES') and not int(os.environ.get('EXT', '0'))
        return strip_marked.table(read_classes(os.environ['SKEL_CLASSES']), depth, read_classes(os.environ['MARKS']), np.load(os.environ['CASCADE_KEEP']),
                                  int(os.environ.get('FORBID') or 0), log=lambda m: print(m, flush=True))
    from strip_cascade_skel import cascade_skeleton
    from strip_forbid import forbid_factor
    log = lambda m: None if 'vertices on the' in m else print(m, flush=True)   # noqa: E731
    sk = cascade_skeleton(read_classes(os.environ['SKEL_CLASSES']), W, depth, nested=True, log=log)
    if os.environ.get('SKEL2_CLASSES'):                    # a second cascade beside the first: SKEL2_CLASSES=file, SKEL2_DEPTH=j
        W2 = read_classes(os.environ['SKEL2_CLASSES'])
        sk = S.product_skeleton(sk, cascade_skeleton(W2, W, int(os.environ.get('SKEL2_DEPTH', '1')), nested=True, log=log))
        log(f'SKEL2: x cascade of {len(W2)} windows, depth {os.environ.get("SKEL2_DEPTH", "1")}')
    if os.environ.get('COST_CLASSES'):                     # the cost-counting depth-1 automaton beside it: COST_CLASSES=file, COST_CAP=0|1
        from strip_weighted_skel import weighted_pair
        sk = S.product_skeleton(sk, weighted_pair(read_classes(os.environ['COST_CLASSES']), int(os.environ.get('COST_CAP', '0')), log=log))
    if os.environ.get('FORBID'):
        sk = S.product_skeleton(sk, forbid_factor(int(os.environ['FORBID']), log=log))
    return np.asarray(S.skeleton_table(sk))


def pruned(tab):
    """EXT=1: the exact one-row pruning beside the skeleton.  The top row pair is tested above, the bottom one (read upside
    down) below; phi still depends on the skeleton state only.  Returns (table P, skeleton state per P state)."""
    if not int(os.environ.get('EXT', '0')):
        return tab, np.arange(tab.shape[0])
    U = one_row_automaton()
    P, kof = product_table(tab, U)
    say(f'EXT: x the exact one-row automaton ({U.shape[0]} states): {P.shape[0]} states over {tab.shape[0]}')
    return P, kof


def window_space(W):
    """(lut: 18-bit letters -> window number, n_u, P = (rows, cols, vals) with f = P u, class label per window)."""
    W = np.asarray(W, dtype=np.int64)
    let = np.array([S.window_letters(int(w)) for w in W], dtype=np.int64)
    idx = (let[:, 0] << 12) | (let[:, 1] << 6) | let[:, 2]
    lut = np.full(1 << 18, -1, dtype=np.int64)
    lut[idx] = np.arange(len(W))
    perm = lambda t: lut[(t[let[:, 0]] << 12) | (t[let[:, 1]] << 6) | t[let[:, 2]]]   # noqa: E731
    s = perm(np.array([SY.swap_col(d) for d in range(64)]))
    v = perm(np.array([SY.flip_col(d) for d in range(64)]))
    pos = np.full(pairwin.NCODES, -1, dtype=np.int64)
    pos[W] = np.arange(len(W))
    gens = [pos[T[W]] for T in S.symmetry_tables(['rot', 'flip'])] + [s, v]
    assert all((g >= 0).all() for g in gens)
    coset = np.minimum.reduce([np.arange(len(W)), s, v, s[v]])
    cls = np.arange(len(W))
    while True:
        new = np.minimum.reduce([cls] + [cls[g] for g in gens])
        if (new == cls).all():
            break
        cls = new
    qs, q = np.unique(coset, return_inverse=True)
    cs, ci = np.unique(cls, return_inverse=True)
    size_q, size_c = np.bincount(q), np.bincount(ci)
    cq = ci[qs]
    nq = np.bincount(cq)                                   # cosets per class
    by = [[] for _ in cs]
    for j, c in enumerate(cq):
        by[c].append(j)
    rows, cols, vals = [], [], []
    keep = nq[cq] > 1
    col = np.full(len(qs), -1)
    col[keep] = np.arange(int(keep.sum()))
    for w in range(len(W)):
        c = ci[w]
        if nq[c] < 2:
            continue
        for j in by[c]:
            rows.append(w)
            cols.append(col[j])
            vals.append((1.0 if j == q[w] else 0.0) - size_q[j] / size_c[c])
    nu = int(keep.sum())
    if SY.ALL_PERIODS:                                     # psi(block of x) - psi(block of F(x)), psi on the classes of 3 x 3 blocks: sums to 0 in time
        from time_coupling_tori import CL
        bx, by_ = ((let[:, 0] >> t & 7) | (let[:, 1] >> t & 7) << 3 | (let[:, 2] >> t & 7) << 6 for t in (0, 3))
        d = np.flatnonzero(CL[bx] != CL[by_])
        rows, cols, vals = np.concatenate([rows, d, d]), np.concatenate([cols, nu + CL[bx[d]], nu + CL[by_[d]]]), np.concatenate([vals, np.ones(len(d)), -np.ones(len(d))])
        nu += int(CL.max()) + 1
    return lut, nu, (np.array(rows), np.array(cols), np.array(vals)), W[cs[ci]]


def smap(tab, perm):
    """The automaton's map for a letter permutation; the numbered reject state (a row of -1) is not reached and stays."""
    from strip_marked import iso
    m = iso(tab, tab, np.asarray(perm))
    un = np.flatnonzero(m < 0)
    assert (tab[un] < 0).all()
    m[un] = un
    return m


def phi_space(tab):
    """Reduced phi columns: (index per k*nl+g, -1 where phi is 0 by symmetry; sign), nl letters (16; 64 for marked strips)."""
    from strip_marked import letter_perms
    K, nl = tab.shape
    gs, gf = letter_perms(nl)
    sig_s, sig_v = smap(tab, gs), smap(tab, gf)
    j = np.arange(K * nl)
    k, g = j // nl, j % nl
    js, jv = sig_s[k] * nl + gs[g], sig_v[k] * nl + gf[g]
    jsv = js[jv]
    mem = np.stack([j, js, jv, jsv])
    sgn = np.array([1, 1, -1, -1])
    zero = (jv == j) | (jv == js) | (jsv == j) | (jsv == js)
    which = np.argmin(mem, axis=0)
    return sig_s, sig_v, mem.min(axis=0), sgn[which], zero


class ImplicitOp:
    """A y <= b with the rows above; one shard per device."""

    def __init__(self, ed, tab, kof, W, dtype, devices):
        torch = pdhg._torch()
        self.torch, self.dtype, self.devices, self.dev0 = torch, dtype, devices, devices[0]
        TOP, BOT = S._topbot()
        key, deg, c, dst = ed['key'], ed['deg'], ed['c'], ed['dst']
        nv_, ne = len(key), len(c)
        K = tab.shape[0]
        a, b = (key >> np.uint64(56)).astype(np.int64), ((key >> np.uint64(50)) & np.uint64(63)).astype(np.int64)
        k = kof[((key >> np.uint64(25)) & np.uint64(0x1FFFFFF)).astype(np.int64)]
        kk = kof[(key & np.uint64(0x1FFFFFF)).astype(np.int64)]      # the bottom pair, read upside down
        lut, nu, (pr, pc, pv), self.cls = window_space(W)
        self.nw, self.K = len(W), K
        *_, prep, psgn, pzero = phi_space(tab)
        off = np.concatenate([[0], np.cumsum(deg, dtype=np.int64)])
        T = lambda x, dt, dev=self.dev0: torch.as_tensor(np.asarray(x), device=dev).to(dt)   # noqa: E731
        # which (state, letter) pairs the rows read
        cuts = [0]
        for i in range(1, len(devices)):
            cuts.append(int(np.searchsorted(off, ne * i // len(devices))))
        cuts.append(nv_)
        self.shards, self.sh, self.b = [], [], []
        nl = self.nl = tab.shape[1]
        used = np.zeros(K * nl, dtype=bool)
        act = T(marks_of(W), torch.int32)                       # marked strips: the window's own mark
        tt, tb = T(TOP, torch.int32), T([SY.flip_pair(int(g)) for g in BOT], torch.int32)
        for d, dev in enumerate(devices):
            v0, v1 = cuts[d], cuts[d + 1]
            e0, e1 = int(off[v0]), int(off[v1])
            dg = T(deg[v0:v1], torch.int64, dev)
            exp = lambda x, dt=torch.int32: torch.repeat_interleave(T(x[v0:v1], dt, dev), dg)   # noqa: E731
            cc = T(c[e0:e1], torch.int32, dev)
            if nl == 64:
                mp, mq, cc = (cc >> 6) & 1, cc >> 7, cc & 63
            src = torch.repeat_interleave(torch.arange(v0, v1, dtype=torch.int32, device=dev), dg)
            pk = exp(k * nl) + tt.to(dev).index_select(0, cc)
            pkk = exp(kk * nl) + tb.to(dev).index_select(0, cc)
            win = T(lut, torch.int32, dev).index_select(0, exp((a << 12) | (b << 6)) + cc)
            assert int(win.min()) >= 0
            if nl == 64:
                own = act.to(dev).index_select(0, win) << 5
                pk += (mp << 4) + own
                pkk += (mq << 4) + own
                del own, mp, mq
            chi = np.array([1 if (x >> 1) & 1 and (x >> 4) & 1 else -1 if not (x >> 1) & 1 and not (x >> 4) & 1 else 0
                            for x in range(64)])
            self.b.append(exp(-chi[b], dtype))
            u_ = torch.zeros(K * nl, dtype=torch.bool, device=dev)
            u_[pk.long()] = True
            u_[pkk.long()] = True
            used |= u_.cpu().numpy()
            self.sh.append(dict(src=src, dst=T(dst[e0:e1], torch.int32, dev), pk=pk, pkk=pkk, win=win))
            self.shards.append({'dev': dev, 'a': e0, 'b': e1})
            del cc, dg, u_
        use = used & ~pzero
        reps = np.unique(prep[use])
        pi = np.full(K * nl, 0, dtype=np.int64)
        pi[use] = np.searchsorted(reps, prep[use])
        self.np_, self.nh, self.nu, self.N = len(reps), nv_, nu, ne
        self.pi, self.ps = T(pi, torch.int32), T(np.where(use, psgn, 0), dtype)
        self.full = (reps, prep, psgn, pzero)              # to write phi on every (state, letter), read or not
        self.o_h, self.o_p = 1, 1 + nv_
        self.o_u = self.o_p + self.np_
        self.o_r = self.o_u + nu                           # MIRROR=M: r(w) - r(reversed w) for row-pair words of 4..M letters (search/strip_mirror.py)
        M_ = int(os.environ.get('MIRROR', '0'))
        self.nr, self.mirror = 0, None
        if M_:
            from strip_marked import letter_perms
            from strip_mirror import mirror_space
            gs, gf = letter_perms(nl)
            j_ = np.arange(K * nl)
            js = phi_space(tab)[0][j_ // nl].astype(np.int64) * nl + np.asarray(gs)[j_ % nl]
            u2 = used.copy()
            u2[js[used]] = True                            # the rows are orbits: the exchanged rows read the exchanged entries
            re, rj, rs, self.nr, info = mirror_space(tab, u2, M_, gs, gf)
            self.mirror = (re, rj, rs)
            self.re, self.rj, self.rs = T(re, torch.int64), T(rj, torch.int64), T(rs, dtype)
            say(f'MIRROR {M_}: {self.nr} words on {len(np.unique(re))} of {int(u2.sum())} entries; (letters, known, usable, variables) {info}')
        self.o_m = self.o_r + self.nr                      # MIRROR3=n: the same for whole strips, words of n columns
        self.nm, n_ = 0, int(os.environ.get('MIRROR3', '0'))
        if n_:
            from strip_marked import letter_perms
            from strip_mirror import strip_words
            gs = np.asarray(letter_perms(nl)[0])
            j_ = np.arange(K * nl)
            u2 = used.copy()
            u2[(phi_space(tab)[0][j_ // nl].astype(np.int64) * nl + gs[j_ % nl])[used]] = True
            mv, ms, self.nm, info = strip_words(key, deg, c, kof, tab, u2, n_, TOP, [SY.flip_pair(int(g)) for g in BOT],
                                                [SY.swap_col(d) for d in range(64)], [SY.flip_col(d) for d in range(64)])
            for sh, d in zip(self.sh, self.shards):
                sh['mv'], sh['ms'] = T(np.maximum(mv[d['a']:d['b']], 0), torch.int32, d['dev']), T(ms[d['a']:d['b']], dtype, d['dev'])
            say(f'MIRROR3 {n_}: {self.nm} variables; (words, usable, share of the rows) {info}')
        self.nv = self.o_m + self.nm
        self.pr, self.pc, self.pv = T(pr, torch.int64), T(pc, torch.int64), T(pv, dtype)
        self.c0 = torch.zeros(self.nv, dtype=dtype, device=self.dev0)
        self.c0[0] = 1
        self.dr = [torch.ones(len(x), dtype=dtype, device=x.device) for x in self.b]
        self.dc = torch.ones(self.nv, dtype=dtype, device=self.dev0)
        self.chunk = 1 << 28

    def fields(self, y, absval=False):
        torch = self.torch
        ph = y[self.o_p:self.o_u].index_select(0, self.pi) * (self.ps.abs() if absval else self.ps) if self.np_ else None
        f = torch.zeros(self.nw, dtype=self.dtype, device=self.dev0)
        f.index_add_(0, self.pr, (self.pv.abs() if absval else self.pv) * y[self.o_u:self.o_r][self.pc])
        if self.nr:
            ph.index_add_(0, self.re, (self.rs.abs() if absval else self.rs) * y[self.o_r:self.o_m][self.rj])
        return y[self.o_h:self.o_p], ph, f

    def A(self, y):
        torch = self.torch
        H, P, F = self.fields(y)
        out = []
        for sh, d in zip(self.sh, self.shards):
            dev = d['dev']
            h, p, f, e = H.to(dev), P.to(dev), F.to(dev) - y[0].to(dev), d['b'] - d['a']
            r = torch.empty(e, dtype=self.dtype, device=dev)
            for i in range(0, e, self.chunk):
                q = slice(i, min(e, i + self.chunk))
                x = h.index_select(0, sh['dst'][q])
                x -= h.index_select(0, sh['src'][q])
                x += p.index_select(0, sh['pk'][q])
                x += p.index_select(0, sh['pkk'][q])
                x += f.index_select(0, sh['win'][q])
                if self.nm:
                    x += y[self.o_m:].to(dev).index_select(0, sh['mv'][q]) * sh['ms'][q]
                r[q] = x
            out.append(r)
        return out

    def window_mass(self, mu):
        z = self.torch.zeros(self.nw, dtype=self.torch.float64, device=self.dev0)
        for sh, m in zip(self.sh, mu):
            z += self.torch.zeros(self.nw, dtype=self.torch.float64, device=m.device).index_add_(0, sh['win'], m.double()).to(self.dev0)
        return z

    def AT(self, mu):
        torch = self.torch
        out = torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)
        for sh, m, d in zip(self.sh, mu, self.shards):
            dev, e = d['dev'], len(m)
            h = torch.zeros(self.nh, dtype=self.dtype, device=dev)
            p = torch.zeros(self.K * self.nl, dtype=self.dtype, device=dev)
            f = torch.zeros(self.nw, dtype=self.dtype, device=dev)
            for i in range(0, e, self.chunk):
                q = slice(i, min(e, i + self.chunk))
                x = m[q]
                h.index_add_(0, sh['dst'][q], x)
                h.index_add_(0, sh['src'][q], x, alpha=-1)
                p.index_add_(0, sh['pk'][q], x)
                p.index_add_(0, sh['pkk'][q], x)
                f.index_add_(0, sh['win'][q], x)
                if self.nm:
                    out[self.o_m:].index_add_(0, sh['mv'][q].to(self.dev0), (x * sh['ms'][q]).to(self.dev0))
            h, p, f = h.to(self.dev0), p.to(self.dev0), f.to(self.dev0)
            out[self.o_h:self.o_p] += h
            out[self.o_p:self.o_u].index_add_(0, self.pi, p * self.ps)
            out[self.o_u:self.o_r].index_add_(0, self.pc, self.pv * f[self.pr])
            if self.nr:
                out[self.o_r:self.o_m].index_add_(0, self.rj, self.rs * p[self.re])
            out[0] -= f.sum()
        return out

    def _abs_stats(self, power):
        torch = self.torch
        inf = math.isinf(power)
        assert inf or power == 1.0
        dc = self.dc
        H, P, F = self.fields(dc, absval=True)
        if inf:                                  # row maxima over the entries of P, not their sums
            P = dc[self.o_p:self.o_u].index_select(0, self.pi) * self.ps.abs()
            F = torch.zeros(self.nw, dtype=self.dtype, device=self.dev0)
            F.scatter_reduce_(0, self.pr, self.pv.abs() * dc[self.o_u:self.o_r][self.pc], reduce='amax')
            if self.nr:
                P.scatter_reduce_(0, self.re, dc[self.o_r:self.o_m][self.rj], reduce='amax')
            F = torch.maximum(F, dc[0])
        else:
            F = F + dc[0]
        rows, col = [], torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)

        def acc(z, i, x):
            if inf:
                z.scatter_reduce_(0, i.long(), x, reduce='amax')
            else:
                z.index_add_(0, i, x)
        for sh, d, dr in zip(self.sh, self.shards, self.dr):
            dev, e = d['dev'], len(dr)
            Hd, Pd, Fd = H.to(dev), P.to(dev), F.to(dev)
            row = torch.empty(e, dtype=self.dtype, device=dev)
            h = torch.zeros(self.nh, dtype=self.dtype, device=dev)
            p = torch.zeros(self.K * self.nl, dtype=self.dtype, device=dev)
            f = torch.zeros(self.nw, dtype=self.dtype, device=dev)
            for i in range(0, e, self.chunk):
                q = slice(i, min(e, i + self.chunk))
                r = Fd.index_select(0, sh['win'][q])
                for nm, v in (('dst', Hd), ('src', Hd), ('pk', Pd), ('pkk', Pd)):
                    x = v.index_select(0, sh[nm][q])
                    r = torch.maximum(r, x) if inf else r + x
                if self.nm:
                    x = dc[self.o_m:].to(dev).index_select(0, sh['mv'][q]) * sh['ms'][q].abs()
                    r = torch.maximum(r, x) if inf else r + x
                row[q] = r * dr[q]
                for nm, z in (('dst', h), ('src', h), ('pk', p), ('pkk', p), ('win', f)):
                    acc(z, sh[nm][q], dr[q])
            rows.append(row)
            h, p, f = h.to(self.dev0), p.to(self.dev0), f.to(self.dev0)
            t = torch.zeros(self.nv, dtype=self.dtype, device=self.dev0)
            t[self.o_h:self.o_p] = h
            acc(t[self.o_p:self.o_u], self.pi, p * self.ps.abs())
            acc(t[self.o_u:self.o_r], self.pc, self.pv.abs() * f[self.pr])
            if self.nr:
                acc(t[self.o_r:self.o_m], self.rj, p[self.re])
            if self.nm:
                acc(t[self.o_m:], sh['mv'].to(self.dev0), (dr * sh['ms'].abs()).to(self.dev0))
            t[0] = f.max() if inf else f.sum()
            col = torch.maximum(col, t) if inf else col + t
        return rows, col * dc

    precondition = pdhg.ThinOperator.precondition
    As = pdhg.ThinOperator.As
    ATs = pdhg.ThinOperator.ATs
    bs = pdhg.ThinOperator.bs
    cs = pdhg.ThinOperator.cs


def edges(W, tab, prefix, mapped=False):
    """Run csrc/implicit_orbits.c (or reuse its files) and read them (mapped: c and dst stay on disk, np.memmap)."""
    if not os.path.exists(prefix + '.done'):
        from strip_marked import letter_perms
        sig_s = smap(tab, letter_perms(tab.shape[1])[0])
        wl, mk = np.zeros(1 << 18, dtype=np.uint8), marks_of(W)
        for w, x in zip(map(int, W), mk):
            l, m, r = S.window_letters(w)
            wl[(l << 12) | (m << 6) | r] = 1 + 2 * int(x)
        wl.tofile(prefix + '.wl')
        with open(prefix + '.tab', 'wb') as fh:
            np.array([tab.shape[0]], dtype=np.int32).tofile(fh)
            np.asarray(tab, dtype=np.int32).tofile(fh)
        with open(prefix + '.sig', 'wb') as fh:
            sig_s.astype(np.int32).tofile(fh)
        r = subprocess.run([binary(), prefix + '.wl', prefix + '.tab', prefix + '.sig', prefix, os.environ.get('LOG2CAP', '28')],
                           stderr=subprocess.STDOUT, stdout=subprocess.PIPE, text=True)
        print(r.stdout, end='', flush=True)
        r.check_returncode()
        open(prefix + '.done', 'w').close()
    rd = lambda e, dt: np.fromfile(f'{prefix}.{e}', dtype=dt)   # noqa: E731
    big = (lambda e, dt: np.memmap(f'{prefix}.{e}', dtype=dt, mode='r')) if mapped else rd   # noqa: E731
    return dict(key=rd('key', np.uint64), deg=rd('deg', np.uint8), c=big('c', np.uint8), dst=big('dst', np.int32))


def canon_keys(a, b, k, kk, sig_s):
    cs, cf = np.array([SY.swap_col(d) for d in range(64)]), np.array([SY.flip_col(d) for d in range(64)])
    mk = lambda a, b, k, kk: (a << 56) | (b << 50) | (k << 25) | kk   # noqa: E731
    fa, fb, fk, fkk = cf[a], cf[b], kk, k
    return np.minimum.reduce([mk(a, b, k, kk), mk(cs[a], cs[b], sig_s[k], sig_s[kk]), mk(fa, fb, fk, fkk),
                              mk(cs[fa], cs[fb], sig_s[fk], sig_s[fkk])])


def lift(op, key, tab, kof, P, W, path, depth0):
    """A point of the same LP at a smaller depth (SAVE=), carried to this skeleton: every state of the deeper automaton lies
    over one state of the coarser one, so phi, h and f are pulled back and all rows keep their slack."""
    z = np.load(path)
    srt = np.argsort(z['W'])                               # the point's windows contain W: its f is restricted (2026-12-25)
    sel = srt[np.minimum(np.searchsorted(z['W'], W, sorter=srt), len(srt) - 1)]
    has = z['W'][sel] == W                                 # WARM_GROW=n: more windows than the point has; f = 0 there, h by n relaxations (grow)
    assert has.all() or int(os.environ.get('WARM_GROW', '0')), 'the point does not cover all windows'
    zf = np.where(has, z['f'][sel], 0)
    if os.environ.get('WARM_EDGES'):                       # the automaton of the point's own graph
        tc = np.fromfile(os.environ['WARM_EDGES'] + '.tab', dtype=np.int32, offset=4).reshape(-1, 16).astype(np.int64)
    else:
        hide = os.environ.pop('SKEL_TABLE', None)
        tc = np.asarray(skeleton(z['W'], depth0))          # on the point's own windows (the cascade depends on them)
        if hide:
            os.environ['SKEL_TABLE'] = hide
    K = tab.shape[0]
    cs = np.full(K, -1, dtype=np.int64)
    cs[0], todo = 0, np.array([0])
    while len(todo):                                       # breadth first, a level at a time
        n, m = tab[todo], tc[cs[todo]]
        q, r = n[n >= 0], m[n >= 0]
        assert (r >= 0).all(), 'the deeper automaton does not refine the coarser one'
        new = cs[q] < 0
        cs[q[new]] = r[new]
        assert (cs[q] == r).all(), 'not a refinement'
        todo = np.unique(q[new])
    phi = z['phi'].reshape(-1, 16)
    full = np.where(cs[:, None] >= 0, phi[np.maximum(cs, 0)], 0).ravel()
    assert not int(os.environ.get('EXT', '0')), 'WARM with EXT is not written'
    sig_s = phi_space(tc)[0]
    M = np.int64(0x1FFFFFF)
    q = key.astype(np.int64)
    kc = canon_keys(q >> 56, (q >> 50) & 63, cs[(q >> 25) & M], cs[q & M], sig_s)
    k0 = z['key'].astype(np.int64)
    at = np.minimum(np.searchsorted(k0, kc), len(k0) - 1)
    hit = k0[at] == kc
    reps, _, _, _ = op.full
    y = np.zeros(op.nv)
    y[0] = float(z['eta'])
    y[op.o_h:op.o_p] = np.where(hit, z['h'][at], 0 if has.all() else z['h'].min())
    y[op.o_p:op.o_u] = full[reps]
    # u: any preimage of f under the projection; f itself on the cosets is one
    n, d = np.zeros(op.nu), np.zeros(op.nu)
    big = op.pv.cpu().numpy() > 0                          # the entries 1 - |q|/|C| of the window's own coset
    r, c = op.pr.cpu().numpy()[big], op.pc.cpu().numpy()[big]
    np.add.at(n, c, zf[r])
    np.add.at(d, c, 1)
    y[op.o_u:op.o_r] = n / np.maximum(d, 1)                # the mirror words start at 0
    if 'u' in z.files and len(z['u']) == op.nu and np.array_equal(z['W'], W):
        y[op.o_u:op.o_r] = z['u']
    if getattr(op, 'nt', 0) and 'theta' in z.files and int(z['theta_n']) <= op.tw:
        n = int(z['theta_n'])                              # a narrower coupling in time: the same function of the last n columns
        full_t = np.zeros(8 ** n)
        full_t[z['theta_id']] = z['theta']
        th = full_t[np.minimum(op.tid % 8 ** n, strip_time_words.flip(op.tid % 8 ** n, n))]
        y[op.o_t:] = strip_time_words.with_bounds(th, op.tat.cpu().numpy(), op.tid, op.tw) if op.bounds else th
    say(f'WARM: depth {depth0} point with eta = {y[0]:.9f}; {int((~hit).sum())} of {len(hit)} vertices have no image')
    return y


def grow(op, y, sweeps, eta):
    """A point of a smaller window set made nearly feasible on the larger one: eta at least the given value, and h(start) raised to what
    its rows ask for, sweeps times (Bellman steps with phi and f fixed).  Only a starting point."""
    torch = op.torch
    y = torch.as_tensor(y, dtype=op.dtype, device=op.dev0).clone()
    y[0] = max(float(y[0]), eta)
    for i in range(sweeps):
        up = torch.zeros(op.nh, dtype=op.dtype, device=op.dev0)
        for r, b, sh in zip(op.A(y), op.b, op.sh):
            up.scatter_reduce_(0, sh['src'].long().to(op.dev0), (r - b).to(op.dev0), reduce='amax')
        y[op.o_h:op.o_p] += up
        if float(up.max()) < 1e-9:
            break
    say(f'WARM_GROW: eta {float(y[0]):.6f}, {i + 1} sweeps, largest violation left {float(up.max()):.3f}, {int((up > 1e-6).sum())} of {op.nh} vertices still rising')
    return y.cpu().numpy()


def lift_mu(ed, prefix, ckpt):
    """The dual point of the coarser LP carried to an automaton split by search/strip_split.py.  The class of a state depends
    on the last step only, so one step of the old Markov chain from any distribution over the old one gives the new masses
    exactly; the lifted dual keeps every constraint of the old LP and violates only those of the split states."""
    old = np.load(os.environ['SKEL_TABLE'])['old'].astype(np.int64)
    rd = lambda e, dt: np.fromfile(f'{prefix}.{e}', dtype=dt)   # noqa: E731
    k0, deg0, c0, sig0 = rd('key', np.uint64).astype(np.int64), rd('deg', np.uint8).astype(np.int64), rd('c', np.uint8), rd('sig', np.int32).astype(np.int64)
    mu0 = np.maximum(np.load(ckpt)['mu'], 0)
    assert (deg0 > 0).all()
    M = np.int64(0x1FFFFFF)
    q = ed['key'].astype(np.int64)
    a, b, p, r = q >> 56, (q >> 50) & 63, old[(q >> 25) & M], old[q & M]
    cs, cf = np.array([SY.swap_col(d) for d in range(64)]), np.array([SY.flip_col(d) for d in range(64)])
    mk = lambda a, b, k, kk: (a << 56) | (b << 50) | (k << 25) | kk   # noqa: E731
    im = np.stack([mk(a, b, p, r), mk(cs[a], cs[b], sig0[p], sig0[r]), mk(cf[a], cf[b], r, p), mk(cs[cf[a]], cs[cf[b]], sig0[r], sig0[p])])
    el, kc = im.argmin(axis=0), im.min(axis=0)
    del im, a, b, p, r
    i = np.minimum(np.searchsorted(k0, kc), len(k0) - 1)
    hit = k0[i] == kc
    maps = np.stack([np.arange(64), cs, cf, cs[cf]])
    # the rows themselves in C (csrc/lift_mu.c, 2026-12-26: numpy took 3 minutes at 2.5 10^8 rows)
    import ctypes
    ar = lambda x, t: np.ascontiguousarray(x, dtype=t)   # noqa: E731
    im, P = np.where(hit, i, -1).astype(np.int64), np.empty(len(ed['c']), dtype=np.float32)
    args = [ar(x, t) for x, t in ((deg0, np.uint8), (c0, np.uint8), (mu0, np.float32), (im, np.int64), (el, np.uint8), (maps, np.uint8), (ed['deg'], np.uint8), (ed['c'], np.uint8), (ed['dst'], np.int32))]
    ptr = [x.ctypes.data_as(ctypes.c_void_p) for x in args]
    f = ctypes.CDLL(binary('lift_mu', shared=True)).lift_mu
    f.restype = ctypes.c_double                            # steps: one per split round between the two automata
    got = f(ctypes.c_int64(len(k0)), *ptr[:3], ctypes.c_int64(len(q)), *ptr[3:], int(os.environ.get('LIFT_STEPS', '1')), P.ctypes.data_as(ctypes.c_void_p))
    assert got >= 0, 'lift_mu failed: letters not increasing, or no memory'
    say(f'WARM_MU: lifted mass {got:.6f} of {mu0.sum():.6f}; {int((~hit).sum())} vertices have no image')
    return P


def main():
    depth = int(sys.argv[1])
    torch = pdhg._torch()
    W = read_classes(os.environ['BASE_CLASSES'])
    tab = skeleton(W, depth)
    say(f'{len(W)} windows, depth {depth}: K {tab.shape[0]}')
    P, kof = pruned(tab)
    with tempfile.TemporaryDirectory(dir=os.environ.get('EDGES_DIR')) as td:
        ed = edges(W, P, os.environ.get('EDGES') or os.path.join(td, 'edges'), mapped=bool(int(os.environ.get('BIG', '0')) and os.environ.get('EDGES')))
    say(f'{len(ed["key"])} vertex orbits, {len(ed["c"])} rows')
    mu_file, mul = (os.environ['EDGES'] + '.mu0.npy') if os.environ.get('EDGES') else None, None
    split_mu = os.environ.get('WARM_MU') and not os.path.exists(os.environ.get('CKPT') or '-')
    if int(os.environ.get('EDGES_ONLY', '0')):             # only write the edge files (EDGES=prefix) and, with WARM_MU, the lifted multipliers (.mu0.npy), without the GPU
        if split_mu:
            np.save(mu_file, lift_mu(ed, os.environ['WARM_EDGES'], os.environ['WARM_MU']))
        return
    if split_mu and mu_file and os.path.exists(mu_file) and os.path.getmtime(mu_file) > os.path.getmtime(os.environ['WARM_MU']):
        mul = np.load(mu_file)
        assert len(mul) == len(ed['c']), 'multipliers of another table'
    devs = pdhg.pick_devices(None)
    fast = int(os.environ.get('FAST', '0'))                # the CUDA sweep of search/strip_fast_lp.py: 17 bytes a row (2026-12-26)
    if fast:
        import strip_fast_lp as FL
        assert P is tab and tab.shape[1] == 16 and not int(os.environ.get('MIRROR', '0')) and not int(os.environ.get('MIRROR3', '0'))
        devs = devs[:1]
        rowgen = float(os.environ.get('ROWGEN', '0'))      # ROWGEN=theta: iterate on the rows with slack < theta only, look at all of them now and then (FL.solve_rows)
        if 'ROWGEN' not in os.environ and 17 * len(ed['c']) + 62 * len(ed["key"]) + 2.0e9 > torch.cuda.get_device_properties(devs[0]).total_memory:
            rowgen = 0.05
            say('more rows than the card holds: ROWGEN=0.05')
        big = int(os.environ.get('BIG', '0')) or 11 * len(ed['c']) + 20 * len(ed['key']) + 1.5e9 > torch.cuda.get_device_properties(devs[0]).total_memory     # not even 5 bytes a row fit: they stay in memory (BIG=1)
        if big:
            import strip_big_lp
            rowgen = rowgen or 0.05
            say(f'the rows stay in memory and go through the card in pieces of {strip_big_lp.CHUNK}')
        op = (strip_big_lp.BigOp if big else FL.FastOp)(ed, tab, W, devs[0], parked=rowgen > 0)
    else:
        op = ImplicitOp(ed, tab, kof, W, torch.float64 if os.environ.get('DTYPE', 'f4') == 'f8' else torch.float32, devs)
    key = ed['key']
    if split_mu and mul is None:
        mul = lift_mu(ed, os.environ['WARM_EDGES'], os.environ['WARM_MU'])
    if not (fast and rowgen):
        ed.clear()
    say(f'LP: {op.N} rows, {op.nv} columns (h {op.nh}, phi {op.np_}, u {op.nu}, mirror {op.nr} + {op.nm}, time blocks {getattr(op, "nt", 0)}) on {devs}')
    ck, kw = os.environ.get('CKPT'), {}
    if ck and os.path.exists(ck):
        z = np.load(ck)
        if len(z['y']) == op.nv and len(z['mu']) == op.N:
            kw = dict(y0=z['y'], mu0=z['mu'], it0=int(z['iterations']), omega0=float(z['omega']), **(dict(mux0=z['mux']) if 'mux' in z.files else {}))
            say(f'resuming at iteration {kw["it0"]}, kkt {float(z["kkt"]):.2e}')

    if os.environ.get('WARM') and 'y0' not in kw:          # WARM=point.npz:DEPTH
        f_, d_ = os.environ['WARM'].rsplit(':', 1)
        kw['y0'] = lift(op, key, tab, kof, P, W, f_, int(d_))
        if int(os.environ.get('WARM_GROW', '0')):
            kw['y0'] = (op.grow if fast else lambda *a: grow(op, *a))(kw['y0'], int(os.environ['WARM_GROW']), float(os.environ.get('WARM_ETA', '0')))
        if mul is not None:
            kw['mu0'] = mul
            kw['omega0'] = max(float(np.load(os.environ['WARM_MU'])['omega']), float(os.environ.get('OMEGA_MIN', '0')))
        if fast:
            say(f'WARM: worst row violation {op.viol(kw["y0"])[1]:.2e}')
        else:
            r_ = op.A(torch.as_tensor(kw['y0'], dtype=op.dtype, device=op.dev0))
            say(f'WARM: worst row violation {max(float((x - b).max()) for x, b in zip(r_, op.b)):.2e}')
            del r_

    if os.environ.get('OMEGA0'):
        kw.setdefault('omega0', float(os.environ['OMEGA0']))

    def save(path, y, mu, info):
        tmp = path + '.tmp.npz'
        np.savez(tmp, y=y, mu=mu, **{q: info[q] for q in ('iterations', 'omega', 'kkt', 'primal', 'dual', 'mux') if info.get(q) is not None})
        os.replace(tmp, path)
    if ck:
        kw.update(checkpoint=lambda y, mu, info: save(ck, y, mu, info), checkpoint_every=float(os.environ.get('CKPT_EVERY', '1800')))
    res = ((lambda op, **k: (strip_big_lp.solve_big if big else FL.solve_rows)(op, ed, tab, W, rowgen, **k)) if fast and rowgen else FL.solve if fast else pdhg.solve_operator_halpern)(
        op, tol=float(os.environ.get('TOL', '1e-6')), max_iter=int(os.environ.get('MAXIT', '300000')),
        log=lambda m: print(m, flush=True), log_every=float(os.environ.get('LOG_EVERY', '300')),
        omega_min=float(os.environ.get('OMEGA_MIN', '0')), **kw)
    say(f'eta = {res.primal_obj!r} (dual {res.dual_obj:.9f}, kkt {res.kkt:.2e} after {res.iterations} iterations)')
    if fast:
        F, slack, mass = op.window_terms(res.y), -op.viol(res.y)[1], op.window_mass(res.mu).cpu().numpy()
    else:
        y = torch.as_tensor(res.y, dtype=op.dtype, device=op.dev0)
        F = op.fields(y)[2]
        slack = min(float((b - r).min()) for b, r in zip(op.b, op.A(y)))
        mass = op.window_mass([torch.as_tensor(res.mu[s['a']:s['b']], dtype=op.dtype, device=s['dev']) for s in op.shards]).cpu().numpy()
    ct = pairwin.canon_table()
    # the classes themselves: read_classes gives every window with ALL_PERIODS=1 (2026-12-26: the printed shares were all "the 69" there)
    sets = {n: np.unique(np.array([int(r) for r in json.load(open(os.path.join(ROOT, 'hpc/units/data', n + '.json')))])) for n in ('S69_classes', 'Gplus_135_classes')}
    cl = ct[W]
    adm = pairwin.admissible_table()[W]                    # with ALL_PERIODS=1 also windows that period 2 forbids; they count as outside
    in69, inG = np.isin(cl, sets['S69_classes']) & adm, np.isin(cl, sets['Gplus_135_classes']) & adm
    say(f'worst row violation {-slack:.2e}; dual mass: the 69 {mass[in69].sum():.4f}, G+ minus them {mass[inG & ~in69].sum():.4f}, '
        f'outside {mass[~inG].sum():.4f}')
    if os.environ.get('SAVE'):
        reps, prep, psgn, pzero = op.full
        at = np.minimum(np.searchsorted(reps, prep), len(reps) - 1)
        phi = np.where((reps[at] == prep) & ~pzero, psgn * res.y[op.o_p:op.o_u][at], 0)
        np.savez(os.environ['SAVE'], upside_down=True, eta=float(res.y[0]), h=res.y[op.o_h:op.o_p].astype(np.float32), key=key, phi=phi.reshape(-1, op.nl), f=F.cpu().numpy(), W=W, u=res.y[op.o_u:op.o_u + op.nu], mass=mass,
                 kkt=res.kkt, dual=res.dual_obj, slack=slack, **(dict(pmass=op.gP.cpu().numpy().astype(np.float32).reshape(-1, op.nl)) if fast else {}), **(dict(theta=res.y[op.o_t:op.o_t + op.ntheta], theta_id=op.tid, theta_n=op.tw, **(dict(theta_bounds=1) if op.bounds else {})) if fast and op.nt else {}), **(dict(zip(('mirror_entry', 'mirror_var', 'mirror_sign'), op.mirror), mirror_r=res.y[op.o_r:op.o_m]) if op.nr else {}))
    if ck:
        save(ck, res.y, res.mu, dict(iterations=res.iterations, omega=res.omega, kkt=res.kkt, primal=res.primal_obj, dual=res.dual_obj, mux=getattr(res, 'mux', None)))


if __name__ == '__main__':
    main()
