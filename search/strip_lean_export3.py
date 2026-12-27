"""Vectorized, sharded Lean export of an exact strip certificate (roadmap S.6d, 2026-12-11).

The format of `strip_lean_export2.py` with PACK=2 (StripRegular.TabCert2, tables read by
NTree.walk of GolDensity/NatTableFast.lean, walks shared through the kernel's cache), built from the
flat product arrays (csrc/product_build.c with PRODUCT_NOTRIM: every reachable vertex) with numpy
instead of Python dictionaries, so that it scales to the A3 certificate (~2e8 vertices, 1.5e9 edges):

* vertex potentials: integer Bellman-Ford from the start vertex (shortest paths, Jacobi sweeps with
  the edges sorted by target and np.minimum.reduceat), as strips.lean_form;
* tables packed from bit arrays, chunks of about CHUNK_BITS bits (Lean decodes a numeral in time
  quadratic in its length, and each definition costs ~5 ms: 16 384 bits is near the optimum);
* padding chunks are inline `.leaf 0` (the walk stops at a leaf), not definitions;
* the chunk definitions are spread over shard modules `StripNAMED<n>` of about SHARD_MB MB each
  (subtrees of SUB leaves are defined next to their chunks), imported by `StripNAME`;
* vertex blocks of BLOCK vertices, PER_FILE blocks a file; each block file also proves the step
  `UpTo lo -> UpTo hi`, so `StripNAMEEdges` chains files, not blocks.

usage: [WORDS=5555,aaaa] python3 search/strip_lean_export3.py NAME CLASSES.json CERT_exact.npz OUTDIR/ [DEPTH]
env: CHUNK_BITS (16384), SHARD_MB (32), SUB (1024), BLOCK (1024), PER_FILE (8), DESC (module text),
FAST (2026-12-11: the mask checker of GolDensity/StripCheck3; state records with the letter masks,
the window masks, state blocks StripNAMESBlk<n>)
Coupled cascade certificates (C-d, 2026-12-14): a certificate with uD (search/strip_group_cert.py COUPLE_C=1)
and CASCADE_CLASSES=classes.json (the skeleton: the cascade of those classes, total) give a
StripRegular.TabCert2C with the coupling table cpl = D c and g_rot, g_flip (search/strip_cpl.to_g), checked by
TabCert2C.fastVertOK2C (GolDensity/StripCheck3C; FAST), or with SYM=1 the orbit checker TabCert2C.vertOKSC
(GolDensity/StripSymC: one vertex per orbit, the coupling checked invariant under swC, flC); the skeleton step is total by construction
(`some _`), so it is sound by `sound_total`; StripNAMEEdges also holds the window checks (coupling terms,
closure, maximum), the density bound and, with ALL_ADM=1 (the certificate's classes are all admissible
classes), the theorem for every period-2 configuration (`winOK_of_split` with an empty Y).
Certificates with a coupling in time (2026-12-26; field psi, strip_implicit_cert.py with ALL_PERIODS=1): the windows are those of all pairs
(x, life x), the skeleton is a total table (SKEL_TABLE, STREAM=1, no SYM: they lack the generation swap), and the theorem holds for every
oscillator (TabCert2C.density_timed, GolDensity/StripTimed)."""
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

CHUNK_BITS = int(os.environ.get('CHUNK_BITS', 16384))
SHARD_MB = float(os.environ.get('SHARD_MB', 32))
SUB = int(os.environ.get('SUB', 1024))
BLOCK = int(os.environ.get('BLOCK', 1024))
PER_FILE = int(os.environ.get('PER_FILE', 8))
SYM = bool(os.environ.get('SYM'))
STREAM = bool(os.environ.get('STREAM'))   # (2026-12-15) stream_graph: no product arrays
FAST = bool(os.environ.get('FAST')) or SYM
INF = np.int64(1) << 62
T0 = time.time()


def log(msg):
    print(f'[{time.time() - T0:7.0f}s] {msg}', flush=True)


def width_unsigned(a):
    return max(1, int(a.max()).bit_length()) if len(a) else 1


def width_signed(a):
    return max(1, int(np.abs(a).max()).bit_length() + 2) if len(a) else 1


class Table:
    """Entries of fixed width, the concatenation (least significant first) of unsigned fields (uint64
    arrays of widths <= 64), in chunks of 2^cb entries."""

    def __init__(self, name, fields):
        self.name = name
        self.fields = [(np.asarray(a, dtype=np.uint64), w) for a, w in fields]
        self.n = len(self.fields[0][0])
        self.W = sum(w for _, w in self.fields)
        for a, w in self.fields:
            assert len(a) == self.n and 1 <= w <= 64
            if w < 64 and len(a):
                assert int(a.max()) < (1 << w), (name, w)
        self.cb = max(0, (max(1, CHUNK_BITS // self.W)).bit_length() - 1)
        self.nch = max(1, -(-self.n // (1 << self.cb)))
        self.bits = (self.nch - 1).bit_length()          # tree depth
        self.M = 1 << max(self.bits - 1, 0)              # walk argument at the root

    def chunks(self):
        """Yield (chunk index, value) for every chunk, in order."""
        S_ = 1 << self.cb
        batch = max(1, (1 << 24) // (S_ * self.W))
        for c0 in range(0, self.nch, batch):
            c1 = min(self.nch, c0 + batch)
            lo, hi = c0 * S_, min(self.n, c1 * S_)
            cols = []
            for a, w in self.fields:
                x = a[lo:hi]
                cols.append(((x[:, None] >> np.arange(w, dtype=np.uint64)) & np.uint64(1)).astype(np.uint8))
            bits = np.concatenate(cols, axis=1)
            pad = (c1 - c0) * S_ - (hi - lo)
            if pad:
                bits = np.concatenate([bits, np.zeros((pad, self.W), dtype=np.uint8)])
            by = np.packbits(bits.reshape(c1 - c0, S_ * self.W), axis=1, bitorder='little')
            for i, r in enumerate(by):
                yield c0 + i, int.from_bytes(r.tobytes(), 'little')

    def walk(self, chunk_idx):
        return f'({self.name}.walk {self.M} ({chunk_idx}))'


def tree_text(name, lo, hi, nch, leaf):
    """A balanced tree over leaves [lo, hi) (hi - lo a power of two); leaves >= nch are zero."""
    if lo >= nch:
        return '.leaf 0'
    if hi - lo == 1:
        return leaf(lo)
    mid = (lo + hi) // 2
    return f'.node ({tree_text(name, lo, mid, nch, leaf)}) ({tree_text(name, mid, hi, nch, leaf)})'


class ShardWriter:
    def __init__(self, outdir, mod):
        self.outdir, self.mod, self.k, self.f, self.size, self.names = outdir, mod, -1, None, 0, []

    def _open(self):
        self.k += 1
        name = f'{self.mod}D{self.k}'
        self.names.append(name)
        self.f = open(os.path.join(self.outdir, f'{name}.lean'), 'w')
        self.f.write(f'import GolDensity.NatTableFast\n\n/-! Data shard {self.k} of `{self.mod}` '
                     f'(generated by `search/strip_lean_export3.py`, do not edit). -/\n\nnamespace StripRegular\n\n')
        self.size = 0

    def write(self, text, boundary=False):
        if self.f is None or (boundary and self.size > SHARD_MB * 1e6):
            self.close()
            self._open()
        self.f.write(text)
        self.size += len(text)

    def close(self):
        if self.f is not None:
            self.f.write('\nend StripRegular\n')
            self.f.close()
            self.f = None


def emit_table(t, sw):
    """Write the chunk and subtree definitions to the shards; return the root definition."""
    zero = set()
    full = 1 << t.bits
    leaf = lambda c: f'.leaf {t.name}_{c}' if c not in zero else '.leaf 0'  # noqa: E731
    use_sub = t.nch > 2 * SUB
    for c, x in t.chunks():
        boundary = use_sub and c % SUB == 0
        if x == 0:
            zero.add(c)
            text = ''
        else:
            text = f'noncomputable def {t.name}_{c} : ℕ := 0x{x:x}\n'
        sw.write(text, boundary=boundary)
        if use_sub and (c % SUB == SUB - 1 or c == t.nch - 1):
            k = c // SUB
            sw.write(f'noncomputable def {t.name}_s{k} : NTree := {tree_text(t.name, k * SUB, (k + 1) * SUB, t.nch, leaf)}\n')
    if use_sub:
        sub_leaf = lambda k: f'{t.name}_s{k}'  # noqa: E731
        nsub = full // SUB

        def tt(lo, hi):
            if lo * SUB >= t.nch:
                return '.leaf 0'
            if hi - lo == 1:
                return sub_leaf(lo)
            mid = (lo + hi) // 2
            return f'.node ({tt(lo, mid)}) ({tt(mid, hi)})'
        return f'noncomputable def {t.name} : NTree := {tt(0, nsub)}\n'
    return f'noncomputable def {t.name} : NTree := {tree_text(t.name, 0, full, t.nch, leaf)}\n'


def bellman_ford(n, s, t, w):
    """Shortest distances from vertex 0 (int64; INF where unreachable)."""
    o = np.argsort(t, kind='stable')
    s, t, w = s[o], t[o], w[o]
    tu, idx = np.unique(t, return_index=True)
    d = np.full(n, INF, dtype=np.int64)
    d[0] = 0
    for sweep in range(1, 10 ** 6):
        ds = d[s]
        cand = np.where(ds < INF, ds + w, INF)
        m = np.minimum.reduceat(cand, idx)
        new = np.minimum(d[tu], m)
        if np.array_equal(new, d[tu]):
            log(f'Bellman-Ford: fixed point after {sweep} sweeps')
            return d
        d[tu] = new
        if sweep % 50 == 0:
            log(f'  sweep {sweep}: {int((new < INF).sum())} reached')
    raise RuntimeError('Bellman-Ford did not converge')


def stream_graph(W_, tab, phiD, D, cplL, sym, TOP, BOT, etaD=0, h0_den=1, theta=None):
    """(2026-12-15, STREAM=1) The numbered vertices, potentials and edges without the product arrays (which
    need ~110 bytes an edge): csrc/implicit_bf.c finds the reachable vertices and the least fixed point h >= 0
    of the max-plus relaxation (h[t] >= h[s] + w', w' the negated weight below), dumped with IMPLICIT_DUMP;
    the potentials are d = -h (any feasible potential serves: the Lean checks are inequalities, and h[start] =
    0).  With sym = (ss, sv) the orbit representatives (least key of the four images) and every edge's target
    representative and group element come from key arithmetic, as SY.vertex_maps.  Returns R1, first_lists,
    key, hv, deg, E, C, nv in the conventions of the explicit path."""
    import subprocess
    import tempfile
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import strip_bf_implicit as BFI
    import strip_sym as SY_
    K = tab.shape[0]
    tmp = tempfile.mkdtemp(dir=os.environ.get('STREAM_TMP'))
    chiL = np.array([S.chi_of_letter(m) for m in range(64)], dtype=np.int64)
    WL = np.zeros(1 << 18, dtype=np.uint8)
    WX = np.zeros(1 << 18, dtype=np.int64)
    for code in map(int, W_):
        l_, m_, r_ = S.window_letters(code)
        j_ = (l_ << 12) | (m_ << 6) | r_
        WL[j_] = 1
        WX[j_] = chiL[m_] * D + (int(cplL[j_]) if cplL is not None else 0) - etaD
    f_wl, f_tab, f_phi, f_wx, f_dump = (os.path.join(tmp, n) for n in ('wl', 'tab', 'phi', 'wx', 'dump'))
    WL.tofile(f_wl)
    WX.tofile(f_wx)
    with open(f_tab, 'wb') as fh:
        np.array([K], dtype=np.int32).tofile(fh)
        tab.astype(np.int32).tofile(fh)
    with open(f_phi, 'wb') as fh:
        np.array([D], dtype=np.int64).tofile(fh)
        phiD.astype(np.int64).tofile(fh)
    env = dict(os.environ, IMPLICIT_WX=f_wx, IMPLICIT_DUMP=f_dump)
    f_h0, f_time = os.path.join(tmp, 'h0'), os.path.join(tmp, 'time')
    if theta is not None:
        BFI.write_time_term(f_time, theta, tab)
        env['IMPLICIT_TIME'] = f_time
    if os.environ.get('H0'):               # (2026-12-26) start from the certificate's potentials instead of 0: H0, H0_KEYS as for strip_bf_implicit.py, H0_TABLE the table they belong to
        old = np.load(os.environ['SKEL_TABLE'])['old'].astype(np.int64)      # its states under those of the split table: one to one apart from the states past the table
        t0_ = np.load(os.environ['H0_TABLE'])['tab'].astype(np.int64)
        num = np.full(len(t0_), -1, dtype=np.int64)
        num[old[old >= 0]] = np.flatnonzero(old >= 0)
        assert (old >= 0).sum() == len(t0_), 'the split table has several states over one: no start from H0'
        assert D % h0_den == 0
        BFI.write_h0(f_h0, t0_, os.environ['H0'], os.environ['H0_KEYS'], num, D // h0_den)      # D here is 4 times the certificate's with SYM
        env.update(IMPLICIT_H0=f_h0, IMPLICIT_H0_SHIFT='16')
    with subprocess.Popen([BFI.binary(), f_wl, f_tab, f_phi, os.environ.get('STREAM_SWEEPS', '5000')], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as r:
        out_ = []
        for line in r.stdout:             # as it comes: a large graph takes minutes a sweep
            log('  implicit_bf: ' + line.rstrip())
            out_ = (out_ + [line])[-20:]
    assert r.returncode == 0 and any(x.startswith('CERTIFIED') for x in out_), 'implicit_bf did not certify the exported weights'
    dump = np.fromfile(f_dump, dtype=np.uint64).reshape(-1, 2)
    for n in (f_wl, f_tab, f_phi, f_wx, f_dump) + tuple(f_ for f_ in (f_h0, f_time) if os.path.exists(f_)):
        os.remove(n)
    os.rmdir(tmp)
    vkey, h = dump[:, 0].copy(), dump[:, 1].view(np.int64).copy()
    del dump
    typ = (vkey >> np.uint64(62)).astype(np.int64)
    log(f'stream: {len(vkey)} vertices ({int((typ == 1).sum())} after one letter, {int((typ >= 2).sum())} after two)')
    M25 = np.uint64(0x1FFFFFF)

    def fields(x):
        return ((x >> np.uint64(56)) & np.uint64(63)).astype(np.int64), ((x >> np.uint64(50)) & np.uint64(63)).astype(np.int64), \
            ((x >> np.uint64(25)) & M25).astype(np.int64), (x & M25).astype(np.int64)

    def ekey(f, a, b, k, kk):     # the exporter's (and Lean's vkey) key: f 60, a 54, b 48, k 24, kk 0
        return (f.astype(np.uint64) << np.uint64(60)) | (a.astype(np.uint64) << np.uint64(54)) | \
            (b.astype(np.uint64) << np.uint64(48)) | (k.astype(np.uint64) << np.uint64(24)) | kk.astype(np.uint64)
    if sym is not None:
        ss, sv = sym
        cs = np.array([SY_.swap_col(x) for x in range(64)], dtype=np.int64)
        cf = np.array([SY_.flip_col(x) for x in range(64)], dtype=np.int64)

    def rep_of(f, a, b, k, kk):
        """(least key of the orbit, the group element t with act t (vertex) = that key's vertex)"""
        k0 = ekey(f, a, b, k, kk)
        if sym is None:
            return k0, np.zeros(len(k0), dtype=np.int64)
        cand = np.stack([k0, ekey(f, cs[a], cs[b], ss[k], ss[kk]), ekey(f, cf[a], cf[b], sv[kk], sv[k]),
                         ekey(f, cs[cf[a]], cs[cf[b]], ss[sv[kk]], ss[sv[k]])])
        t = np.argmin(cand, axis=0)
        return cand[t, np.arange(len(k0))], t.astype(np.int64)

    # the numbered vertices: after two letters (types 2, 3), orbit representatives with SYM
    sel = np.flatnonzero(typ >= 2)
    keys, hvs = [], []
    CH = 1 << 24
    for c0 in range(0, len(sel), CH):
        ix = sel[c0:c0 + CH]
        a, b, k, kk = fields(vkey[ix])
        f = (typ[ix] == 3).astype(np.int64)
        kr, _ = rep_of(f, a, b, k, kk)
        k0 = ekey(f, a, b, k, kk)
        isr = kr == k0
        keys.append(k0[isr])
        hvs.append(-h[ix][isr])
    key = np.concatenate(keys)
    hv = np.concatenate(hvs)
    del keys, hvs
    o = np.argsort(key, kind='stable')
    key, hv = key[o], hv[o]
    assert (np.diff(key) > 0).all()
    nv = len(key)
    f3 = (key >> np.uint64(60)) == 1
    C = max(0, int((-hv[f3]).max())) if f3.any() else 0
    log(f'stream: {nv} numbered vertices{" (orbit representatives)" if sym is not None else ""}, C {C}')

    # the window letters after (a, b), and the edges of the numbered vertices (sorted by letter)
    nxt = [[] for _ in range(4096)]
    for j_ in np.flatnonzero(WL).tolist():
        nxt[j_ >> 6].append(j_ & 63)
    deg_ab = np.array([len(x) for x in nxt], dtype=np.int64)
    let_ab = [np.array(x, dtype=np.int64) for x in nxt]
    a_all = ((key >> np.uint64(54)) & np.uint64(63)).astype(np.int64)
    b_all = ((key >> np.uint64(48)) & np.uint64(63)).astype(np.int64)
    deg = deg_ab[a_all * 64 + b_all]
    TOPa, BOTa = np.asarray(TOP, dtype=np.int64), np.asarray(BOT, dtype=np.int64)
    E = np.zeros(int(deg.sum()), dtype=np.int64)
    pos = 0
    live_deg = np.zeros(nv, dtype=np.int64)     # (2026-12-19) a pruned skeleton: only the live successors
    CHV = 1 << 22
    for c0 in range(0, nv, CHV):
        ks = key[c0:c0 + CHV]
        a = a_all[c0:c0 + CHV]
        b = b_all[c0:c0 + CHV]
        k = ((ks >> np.uint64(24)) & np.uint64(0xFFFFFF)).astype(np.int64)
        kk = (ks & np.uint64(0xFFFFFF)).astype(np.int64)
        dg = deg[c0:c0 + CHV]
        src = np.repeat(np.arange(len(ks)), dg)
        ab = a[src] * 64 + b[src]
        start = np.concatenate([[0], np.cumsum(dg)[:-1]])
        rank = np.arange(len(src)) - np.repeat(start, dg)
        # the letters c in increasing order for each (a, b)
        offs = np.concatenate([[0], np.cumsum(deg_ab)])
        flat = np.concatenate(let_ab) if deg_ab.sum() else np.zeros(0, dtype=np.int64)
        c = flat[offs[ab] + rank]
        k2, kk2 = tab[k[src], TOPa[c]], tab[kk[src], BOTa[c]]
        lv = (k2 >= 0) & (kk2 >= 0)
        src, c, k2, kk2 = src[lv], c[lv], k2[lv], kk2[lv]
        live_deg[c0:c0 + CHV] = np.bincount(src, minlength=len(ks))
        kr, t = rep_of(np.ones(len(c), dtype=np.int64), b[src], c, k2, kk2)
        num = np.searchsorted(key, kr)
        assert (num < nv).all() and (key[np.minimum(num, nv - 1)] == kr).all(), 'edge target not numbered'
        E[pos:pos + len(c)] = c + 64 * (4 * num + t if sym is not None else num)
        pos += len(c)
    E = E[:pos]
    deg = live_deg
    log(f'stream: {len(E)} edges, max degree {int(deg.max())}')

    # the '1' vertices (first letter d0) and their edges to the numbered vertices
    s1 = np.flatnonzero(typ == 1)
    a1, _, k1, kk1 = fields(vkey[s1])
    R1 = {(int(x), int(y), int(z_)): int(-hh) for x, y, z_, hh in zip(a1, k1, kk1, h[s1])}
    for d0 in range(64):                     # first letters that begin no window: start weight only
        k0_, kk0_ = int(tab[0, TOP[d0]]), int(tab[0, BOT[d0]])
        if k0_ >= 0 and kk0_ >= 0:
            R1.setdefault((d0, k0_, kk0_), int(phiD[0, BOT[d0]] - phiD[0, TOP[d0]]))
    pairs = {}
    for j_ in np.flatnonzero(WL).tolist():
        pairs.setdefault(j_ >> 12, set()).add((j_ >> 6) & 63)
    first_lists = []
    ones = set(zip(a1.tolist(), k1.tolist(), kk1.tolist()))
    for (d0, k0_, kk0_) in sorted(R1):
        lst = []
        if (d0, k0_, kk0_) in ones:
            for d1 in sorted(pairs.get(d0, ())):
                k2, kk2 = int(tab[k0_, TOP[d1]]), int(tab[kk0_, BOT[d1]])
                if k2 < 0 or kk2 < 0:
                    continue
                kr, t = rep_of(np.zeros(1, dtype=np.int64), np.array([d0]), np.array([d1]), np.array([k2]),
                               np.array([kk2]))
                num = int(np.searchsorted(key, kr[0]))
                assert num < nv and key[num] == kr[0]
                lst.append((d1, 4 * num + int(t[0]) if sym is not None else num))
        first_lists.append(lst)
    return R1, first_lists, key, hv, deg, E, C, nv


def main(name, classes, cert, outdir, depth=4):
    p, mod = name, f'Strip{name}'
    z = np.load(cert)
    W_ = S.window_set('classes:' + classes)
    TIMED = 'psi' in z.files
    WIDE = TIMED and 'theta' in z.files                 # the coupling in time on 3 x w blocks (GolDensity/StripTimedWide)
    if TIMED:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from strip_bf_implicit import all_period_windows
        W_ = all_period_windows()
        assert FAST and STREAM and not SYM and os.environ.get('SKEL_TABLE') and np.array_equal(W_, z['W'])
    XFMT = 'XD' in z.files      # (2026-12-19) a coupled bound of search/strip_coupled_exact.py X0= (eta > 0)
    from fractions import Fraction as _Fr
    if XFMT:
        D = int(z['D'])
        eta_ = _Fr(int(z['eta_num']), int(z['eta_den']))
        CPL = True
        if int(z['forbid']) if 'forbid' in z.files else 0:
            os.environ.setdefault('FORBID', str(int(z['forbid'])))
            assert int(z['forbid_split']) if 'forbid_split' in z.files else False, \
                'Lean export of a pruned certificate needs the split factor (FORBID_SPLIT=1)'
            os.environ['FORBID_SPLIT'] = '1'
        if str(z['words']) and not os.environ.get('WORDS'):
            os.environ['WORDS'] = str(z['words'])
        if 'recency' in z.files and str(z['recency']):
            os.environ['RECENCY'] = str(z['recency'])    # (2026-12-19) memory across deaths: total, like the cascade
    else:
        phiD, D = z['phiD'].astype(np.int64), int(z['D'])
        eta_ = _Fr(0)
        CPL = 'uD' in z.files
    assert (eta_ * D).denominator == 1
    etaD = int(eta_ * D)
    if os.environ.get('SKEL_TABLE') and not os.environ.get('FORBID'):
        # (2026-12-26) a total table: sound by sound_total
        from types import SimpleNamespace as _NS
        zt_ = np.load(os.environ['SKEL_TABLE'])
        assert (zt_['tab'] >= 0).all(), 'without FORBID the table must be total'
        FP_, sk = None, _NS(K=len(zt_['tab']))
    elif os.environ.get('SKEL_TABLE'):
        # (2026-12-25) an explicit automaton in the split form of search/strip_table_split.py: each state carries its states of
        # D_w^up and D_w^down, which is all that the soundness proof (search/strip_lean_forbid_sound.py) reads
        from types import SimpleNamespace as _NS
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from strip_forbid import forbid_skeleton as _fsk
        zt_ = np.load(os.environ['SKEL_TABLE'])
        assert int(zt_['width']) == int(os.environ['FORBID']) and os.environ.get('FORBID_SPLIT') and not os.environ.get('WORDS')
        if 'U' in zt_.files:                 # chosen words as well (search/strip_table_split_words.py): the up factor is stored, the down one is it upside down
            U_l = zt_['U'].tolist()
            fl_ = [((g_ & 5) << 1) | ((g_ >> 1) & 5) for g_ in range(16)]
            UP_ = S.Skeleton(lambda s_, g_: S.DEAD if s_ == S.DEAD or U_l[s_][g_] < 0 else U_l[s_][g_], 0, 'U')
            DN_ = S.Skeleton(lambda s_, g_: S.DEAD if s_ == S.DEAD or U_l[s_][fl_[g_]] < 0 else U_l[s_][fl_[g_]], 0, 'D')
            UP_.layers = int(zt_['layers'])
            UP_.below = [zt_['V'].astype(np.int64)] if 'V' in zt_.files else None      # (2026-12-26) a small automaton in place of the extension automata
        else:
            UP_, DN_ = _fsk(int(os.environ['FORBID']), side='up'), _fsk(int(os.environ['FORBID']), side='down')
        # these automata number their states as they are first visited: visit them in the order of strip_table_split.py, before
        # strip_lean_forbid_sound.py walks them in its own, and check that the stored states are the right ones
        tU_, tD_ = (np.asarray(S.skeleton_table(x_)).astype(np.int64) for x_ in (UP_, DN_))
        t_, u_, d_ = (zt_[n_].astype(np.int64) for n_ in ('tab', 'up', 'dn'))
        if 'U' in zt_.files:                 # stored by the up factor's numbers; DN_ has its own
            assert (tU_ == zt_['U']).all()
            d_ = np.array([DN_.index.get(q_, -1) for q_ in range(len(tU_))], dtype=np.int64)[d_]
            assert (d_ >= 0).all()
        go_ = (tU_[u_] >= 0) & (tD_[d_] >= 0)
        assert u_[0] == 0 and d_[0] == 0 and ((t_ >= 0) == go_).all()
        assert (u_[t_][go_] == tU_[u_][go_]).all() and (d_[t_][go_] == tD_[d_][go_]).all()
        pr_, kf_ = np.unique(np.stack([u_, d_], axis=1), axis=0, return_inverse=True)
        FP_ = _NS(states=[(int(a_), int(b_)) for a_, b_ in pr_])
        sk = inner_ = _NS(K=len(zt_['tab']), states=[(k_, int(f_)) for k_, f_ in enumerate(kf_.ravel())])
        assert STREAM, 'SKEL_TABLE: STREAM=1'
    elif os.environ.get('CASCADE_CLASSES'):
        # (2026-12-14) the cascade skeleton (search/strip_cascade_skel.py): total, sound by sound_total
        import json as _json
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from strip_cascade_skel import cascade_skeleton
        from gol_density import pairwin as _pw
        Wsk = np.intersect1d(_pw.class_members([int(r) for r in _json.load(open(os.environ['CASCADE_CLASSES']))]),
                             np.flatnonzero(_pw.admissible_table()))
        inner_ = cascade_skeleton(Wsk, W_, depth, nested=not os.environ.get('NO_NEST'))
        FP_ = None
        if os.environ.get('FORBID'):
            # (2026-12-19) the pruning factor, split (D_w^up x D_w^down), as search/strip_coupled_eta.py builds it
            assert os.environ.get('FORBID_SPLIT'), 'FORBID needs FORBID_SPLIT=1 for the Lean soundness (ProdCert)'
            from strip_forbid import forbid_skeleton as _fsk
            UP_, DN_ = _fsk(int(os.environ['FORBID']), side='up'), _fsk(int(os.environ['FORBID']), side='down')
            FP_ = S.product_skeleton(UP_, DN_)
            inner_ = S.product_skeleton(inner_, FP_)
        sk = S.with_words_env(inner_)
    else:
        sk = S.with_words_env(S.product_skeleton(S.extension_skeleton(W_, depth, 'up'),
                                                 S.extension_skeleton(W_, depth, 'down')))
    tab = zt_['tab'].astype(np.int64) if os.environ.get('SKEL_TABLE') else S.skeleton_table(sk).astype(np.int64)
    TOTAL = bool((tab >= 0).all())
    FORBID_ = bool(os.environ.get('CASCADE_CLASSES') or os.environ.get('SKEL_TABLE')) and FP_ is not None
    if CPL:
        assert FAST, 'coupled certificates: FAST=1'
        assert TOTAL or FORBID_, 'coupled certificates are exported with a total skeleton (the cascade) or with pruning'
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import strip_cpl
        import scipy.sparse as _sp
        if XFMT:
            # phi and the coupling functions g_rot, g_flip from the LP columns (as strip_bf_implicit.coupled_weights)
            import strip_bf_implicit as _BFI
            wx_ = _BFI.coupled_weights(z, W_, D, tab.shape[0])
            phiD = wx_['phiD']
            Wc_ = np.asarray(W_, dtype=np.int64)
            chiW_ = np.array([S.chi_of_letter(S.window_letters(int(c_))[1]) for c_ in Wc_], dtype=np.int64)
            WXw_ = np.array([wx_['WX'][(lambda t: (t[0] << 12) | (t[1] << 6) | t[2])(S.window_letters(int(c_)))]
                             for c_ in Wc_], dtype=np.int64)
            cDW = WXw_ - chiW_ * D + etaD          # WX = D chi - D eta + sum_T [g_T(T w) - g_T(w)]
        else:
            Wc_ = z['cpl_W'].astype(np.int64)
            assert np.array_equal(Wc_, np.asarray(W_, dtype=np.int64)), 'window set differs from the certificate'
            U_ = _sp.csr_matrix((z['cpl_data'], z['cpl_indices'], z['cpl_indptr']), shape=(len(Wc_), len(z['uD'])))
            cDW = (U_.astype(np.int64) @ z['uD'].astype(np.int64)).astype(np.int64)
        tDW = np.zeros_like(cDW)                        # the coupling in time, psi(x) - psi(life x)
        if TIMED:
            psi_ = z['psi'].astype(np.int64)
            lt_ = np.array([S.window_letters(int(c_)) for c_ in Wc_], dtype=np.int64)
            bl_ = [(lt_[:, 0] >> s_ & 7) | (lt_[:, 1] >> s_ & 7) << 3 | (lt_[:, 2] >> s_ & 7) << 6 for s_ in (0, 3)]
            tDW = psi_[bl_[0]] - psi_[bl_[1]]
        assert strip_cpl.check_zero_orbit_sums(Wc_, cDW - tDW)
        gR_, gF_ = strip_cpl.to_g(Wc_, cDW - tDW)
        cplL = np.zeros(1 << 18, dtype=np.int64)        # by letters a * 4096 + b * 64 + d
        gRL, gFL = np.zeros(1 << 18, dtype=np.int64), np.zeros(1 << 18, dtype=np.int64)
        for i_, code in enumerate(Wc_.tolist()):
            l_, m_, r_ = S.window_letters(code)
            j_ = (l_ << 12) | (m_ << 6) | r_
            cplL[j_], gRL[j_], gFL[j_] = cDW[i_], gR_[i_], gF_[i_]
        log(f'coupling: {len(z["uD"]) if "uD" in z.files else "g"} unknowns, |cpl| <= {int(np.abs(cDW).max())} (D {D}), eta {etaD}/{D}, g_flip nonzero on '
            f'{int((gF_ != 0).sum())} windows')
    K = sk.K
    assert K == phiD.shape[0] and K < 2 ** 24
    TOP, BOT = S._topbot()

    if SYM:
        # (2026-12-11) the orbit checker (GolDensity/StripSym): phi averaged over the symmetry group
        # {1, s, v, sv} (exactly feasible: the edge set is invariant), D -> 4 D
        import strip_sym as SY
        perm_s = [SY.swap_pair(g) for g in range(16)]
        perm_f = [SY.flip_pair(g) for g in range(16)]
        ss, sv = SY.skeleton_map(tab, perm_s), SY.skeleton_map(tab, perm_f)
        ar = np.arange(K)
        assert (ss[ss] == ar).all() and (sv[sv] == ar).all() and (ss[sv] == sv[ss]).all()
        ssv = ss[sv]
        gs, gf = np.array(perm_s), np.array(perm_f)
        phiD = phiD + phiD[ss][:, gs] - phiD[sv][:, gf] - phiD[ssv][:, gs[gf]]
        D *= 4
        assert (phiD[ss][:, gs] == phiD).all() and (phiD[sv][:, gf] == -phiD).all()
        etaD *= 4
        if CPL:   # (2026-12-15) the coupling scales with D, and must be invariant under swC, flC (cplSymOK)
            cplL, gRL, gFL = 4 * cplL, 4 * gRL, 4 * gFL
            ab_ = np.arange(1 << 18)
            la_, lb_, ld_ = ab_ >> 12, (ab_ >> 6) & 63, ab_ & 63
            for m_ in (SY.swap_col, SY.flip_col):
                mm_ = np.array([m_(x_) for x_ in range(64)])
                assert np.array_equal(cplL[(mm_[la_] << 12) | (mm_[lb_] << 6) | mm_[ld_]], cplL), \
                    ('the coupling is not invariant under the letter symmetries (a vertex of the LP, e.g. from an interior-point '
                     'solve with crossover: take the point from PDHG, whose iterates stay symmetric on the symmetric LP, '
                     'or export without SYM)')
            del ab_, la_, lb_, ld_
        log(f'SYM: phi symmetrized, D {D}')

    if STREAM:
        R1, first_lists, key, hv, deg, E, C, nv = stream_graph(W_, tab, phiD, D, cplL if CPL else None,
                                                               (ss, sv) if SYM else None, TOP, BOT, etaD, int(z['D']),
                                                               z['theta'].astype(np.int64) if WIDE else None)
        R1keys = sorted(R1)
    else:
        os.environ['PRODUCT_NOTRIM'] = '1'
        PA = S.build_product_arrays(W_, sk)
        log(f'{len(W_)} windows, K {K}, {PA.nverts} vertices, {len(PA.src)} edges')
        nverts = PA.nverts
        if SYM:
            ts, tv = SY.vertex_maps(PA, ss, sv)
        # potentials: shortest paths from the start (eta = 0), as strips.lean_form
        st = PA.kind == 0                        # (int32 indices: the A3 product has 1.5e9 edges)
        s, t, c = PA.src[st], PA.dst[st], PA.c[st]
        chi = PA.chi[st].astype(np.int64)
        w = phiD[PA.kk[st], BOT[c]] - phiD[PA.k[st], TOP[c]] - np.where(chi != 127, chi * D - etaD, 0)
        if CPL:   # the window edge (a, b, d) also reads -cpl(a, b, d) (TabCert2C.xC)
            sv_ = s
            lk_ = (PA.va[sv_].astype(np.int64) << 12) | (PA.vb[sv_].astype(np.int64) << 6) | c.astype(np.int64)
            w = w - np.where(chi != 127, cplL[lk_], 0)
            del lk_, sv_
        del chi, st
        for a in ('src', 'dst', 'kind', 'k', 'kk', 'c', 'chi'):
            setattr(PA, a, None)
        # (2026-12-11) BF_CACHE: the distances survive a killed job (A3: 75 min of sweeps), keyed by the
        # graph size and the scale D; the asserts below recheck them against the edges
        cache = os.environ.get('BF_CACHE')
        tag = np.array([len(PA.vtype), len(s), D], dtype=np.int64)
        d = None
        if cache and os.path.exists(cache):
            zc = np.load(cache)
            if np.array_equal(zc['tag'], tag):
                d = zc['d']
                log(f'Bellman-Ford: distances from {cache}')
        if d is None:
            d = bellman_ford(len(PA.vtype), s, t, w)
            if cache:
                np.savez(cache + '.tmp.npz', d=d, tag=tag)
                os.replace(cache + '.tmp.npz', cache)
        vt = PA.vtype
        assert (d[vt >= 2] < INF).all()
        assert (d[s] + w >= d[t]).all()
        del w

        # numbering of the vertices after two letters by their key
        v2 = np.flatnonzero((vt == 3) | (vt == 4))
        f = (vt[v2] == 4).astype(np.uint64)
        key = ((f << np.uint64(60)) | (PA.va[v2].astype(np.uint64) << np.uint64(54))
               | (PA.vb[v2].astype(np.uint64) << np.uint64(48)) | (PA.vk[v2].astype(np.uint64) << np.uint64(24))
               | PA.vkk[v2].astype(np.uint64))
        if SYM:
            # one vertex per orbit, the least key; every edge names its target's representative and the
            # group element t (act t = S^(t & 1) V^(t >> 1)) carrying the target to it
            keyv = np.zeros(nverts, dtype=np.uint64)
            keyv[v2] = key
            assert (d[ts] == d).all() and (d[tv] == d).all()
            cand = np.stack([np.arange(nverts), ts, tv, ts[tv]])          # act 0, 1, 2, 3
            tbest = np.argmin(keyv[cand], axis=0)
            repv = cand[tbest, np.arange(nverts)]
            isrep = np.zeros(nverts, dtype=bool)
            isrep[v2] = repv[v2] == v2
            log(f'SYM: {int(isrep.sum())} representatives of {len(v2)} vertices')
            key = key[isrep[v2]]
            v2 = v2[isrep[v2]]
            del cand
        o = np.argsort(key, kind='stable')
        v2, key = v2[o], key[o]
        assert (np.diff(key) > 0).all()
        nv = len(v2)
        num = np.full(nverts, -1, dtype=np.int64)
        num[v2] = np.arange(nv)
        hv = d[v2]
        C = max(0, int((-d[vt == 4]).max()))

        # successors of the numbered vertices (sorted by letter), and of the '1' vertices
        e2 = (vt[s] == 3) | (vt[s] == 4)
        if SYM:
            e2 &= isrep[s]
            es, ec, ej = num[s[e2]], c[e2].astype(np.int64), 4 * num[repv[t[e2]]] + tbest[t[e2]]
            assert (num[repv[t[e2]]] >= 0).all()
        else:
            es, ec, ej = num[s[e2]], c[e2].astype(np.int64), num[t[e2]]
        assert (ej >= 0).all()
        oe = np.lexsort((ec, es))
        es, ec, ej = es[oe], ec[oe], ej[oe]
        deg = np.bincount(es, minlength=nv)
        E = ec + 64 * ej
        log(f'{nv} numbered vertices, {len(E)} edges, max degree {int(deg.max())}, C {C}')

        v1 = np.flatnonzero(vt == 2)
        R1 = {(int(PA.va[v]), int(PA.vk[v]), int(PA.vkk[v])): int(d[v]) for v in v1}
        vid1 = {(int(PA.va[v]), int(PA.vk[v]), int(PA.vkk[v])): int(v) for v in v1}
        for d0 in range(64):                     # first letters that begin no window: start weight only
            k0, kk0 = int(tab[0, TOP[d0]]), int(tab[0, BOT[d0]])
            if k0 >= 0 and kk0 >= 0:
                R1.setdefault((d0, k0, kk0), int(phiD[0, BOT[d0]] - phiD[0, TOP[d0]]))
        R1keys = sorted(R1)
        e1 = vt[s] == 2
        firsts = {}
        for sv_, cv, tv_ in zip(s[e1].tolist(), c[e1].astype(np.int64).tolist(), t[e1].tolist()):
            firsts.setdefault(sv_, []).append((cv, int(4 * num[repv[tv_]] + tbest[tv_]) if SYM else int(num[tv_])))
        first_lists = [sorted(firsts.get(vid1.get(r, -1), [])) for r in R1keys]

    # tables
    trip = {}
    for code in map(int, W_):
        l, m, r = S.window_letters(code)
        trip.setdefault((l, m), set()).add(r)
    voff, ve = [0], []
    for a in range(64):
        for b in range(64):
            ve.extend(sorted(trip.get((a, b), ())))
            voff.append(len(ve))
    T_voff = Table(f'{p}VOff', [(np.array(voff), width_unsigned(np.array(voff)))])
    T_ve = Table(f'{p}VE', [(np.array(ve), 6)])
    Wn, Wp = max(1, K.bit_length()), width_signed(phiD.ravel())
    if WIDE:                                           # one bound for phi and theta (density_timedW)
        from strip_bf_implicit import write_time_term
        theta_ = z['theta'].astype(np.int64)
        Wp = max(Wp, width_signed(theta_))
        w_, hist_ = write_time_term(None, theta_, tab)
        Wq = 3 * (w_ - 1)
    if FAST:
        # one record per state: 16 x (next, phi), then the letter masks tm, bm (GolDensity/StripCheck3)
        live = tab >= 0
        bits = np.uint64(1) << np.arange(64, dtype=np.uint64)
        tmask = np.bitwise_or.reduce(np.where(live[:, TOP], bits, np.uint64(0)), axis=1)
        bmask = np.bitwise_or.reduce(np.where(live[:, BOT], bits, np.uint64(0)), axis=1)
        flds = []
        if SYM:
            Wk = max(1, (K - 1).bit_length())
            for g in range(16):
                nx = tab[:, g]
                img = [np.where(nx >= 0, m_[np.maximum(nx, 0)], 0) for m_ in (ss, sv, ssv)]
                flds += [(nx + 1, Wn)] + [(x_, Wk) for x_ in img] + [(phiD[:, g] + (1 << (Wp - 1)), Wp)]
            flds += [(ss, Wk), (sv, Wk), (ssv, Wk)]
            Wg = Wn + 3 * Wk + Wp
        else:
            for g in range(16):
                flds += [(tab[:, g] + 1, Wn), (phiD[:, g] + (1 << (Wp - 1)), Wp)]
            Wg = Wn + Wp
        T_sp = Table(f'{p}SP', flds + [(tmask, 64), (bmask, 64)] + ([(h_, Wq) for h_ in (hist_[0], hist_[2], hist_[1], hist_[3])] if WIDE else []))
        vmask = np.zeros(4096, dtype=np.uint64)
        for (a, b), ds in trip.items():
            for d_ in ds:
                vmask[a * 64 + b] |= np.uint64(1) << np.uint64(d_)
        T_vm = Table(f'{p}VMask', [(vmask, 64)])
        del live, tmask, bmask, flds
    else:
        T_sp = Table(f'{p}SP', [((tab.ravel() + 1), Wn), (phiD.ravel() + (1 << (Wp - 1)), Wp)])
        assert T_sp.cb >= 4
    We = max(1, (64 * (4 if SYM else 1) * nv).bit_length())
    T_e0 = Table('probe', [(np.zeros(1, dtype=np.uint64), We)])
    ecb = T_e0.cb
    # chunk-aligned edge lists: a vertex's edges never straddle a chunk
    offa = np.zeros(nv, dtype=np.int64)
    pos, S_ = 0, 1 << ecb
    for i, dg in enumerate(deg.tolist()):
        if dg and (pos >> ecb) != ((pos + dg - 1) >> ecb):
            pos = (pos + S_ - 1) & ~(S_ - 1)
        offa[i] = pos
        pos += dg
    Ea = np.zeros(pos, dtype=np.int64)
    start = np.concatenate([[0], np.cumsum(deg)[:-1]])
    Ea[np.repeat(offa, deg) + (np.arange(len(E)) - np.repeat(start, deg))] = E
    Wh, Wo, Wd = width_signed(hv), max(1, pos.bit_length()), max(1, int(deg.max()).bit_length())
    T_rec = Table(f'{p}Rec', [(key, 61), (hv + (1 << (Wh - 1)), Wh), (offa, Wo), (deg, Wd)])
    T_e = Table(f'{p}E', [(Ea, We)])
    assert T_e.cb == ecb
    log(f'E padded {len(E)} -> {pos}; widths SP {T_sp.W} Rec {T_rec.W} E {T_e.W}; '
        f'chunk entries SP {1 << T_sp.cb} Rec {1 << T_rec.cb} E {1 << T_e.cb}')

    os.makedirs(outdir, exist_ok=True)
    sw = ShardWriter(outdir, mod)
    roots = []
    extra_tabs = ()
    if CPL:
        Wcp, Wgr, Wgf = width_signed(cplL), width_signed(gRL), width_signed(gFL)
        T_cpl = Table(f'{p}Cpl', [(cplL + (1 << (Wcp - 1)), Wcp)])
        T_gr = Table(f'{p}GR', [(gRL + (1 << (Wgr - 1)), Wgr)])
        T_gf = Table(f'{p}GF', [(gFL + (1 << (Wgf - 1)), Wgf)])
        extra_tabs = (T_cpl, T_gr, T_gf)
        if TIMED:
            Wps = width_signed(psi_)
            T_ps = Table(f'{p}PS', [(psi_ + (1 << (Wps - 1)), Wps)])
            extra_tabs += (T_ps,)
        if WIDE:
            T_th = Table(f'{p}TH', [(theta_ + (1 << (Wp - 1)), Wp)])
            extra_tabs += (T_th,)
    for tb in (T_voff, T_ve, T_sp, T_rec, T_e) + ((T_vm,) if FAST else ()) + extra_tabs:
        roots.append(emit_table(tb, sw))
        log(f'  {tb.name}: {tb.nch} chunks, depth {tb.bits}')
    sw.close()

    def fget(tb, idx):
        return f'(NTree.fld {tb.walk(f"{idx} >>> {tb.cb}")} (({idx} % {1 << tb.cb}) * {tb.W}) {tb.W})'
    if FAST:
        # the hot path in raw Nat operations (GolDensity/StripCheck3: NTree.rwalk, NTree.rfld)
        def rwalk(tb, idx):
            return f'({tb.name}.rwalk {tb.M} (Nat.shiftRight {idx} {tb.cb}))'
        FLD, ADD = 'NTree.rfld', (lambda a, b: f'(Nat.add ({a}) {b})')  # noqa: E731
        spw = rwalk(T_sp, 'k')
        spr = f'Nat.mul (Nat.mod k {1 << T_sp.cb}) {T_sp.W}'
        spo = f'Nat.add ({spr}) (Nat.mul g {Wg})'
        ph_off = Wn + 3 * Wk if SYM else Wn                     # offset of phi in a (k, g) entry
        rw = rwalk(T_rec, 'i')
        mo = 16 * Wg + (3 * Wk if SYM else 0)                     # offset of the masks in a state record
        ro = f'Nat.mul (Nat.mod i {1 << T_rec.cb}) {T_rec.W}'
        ew = rwalk(T_e, 'o')
        eline = (f'let e := NTree.rfld {ew} (Nat.mul (Nat.add (Nat.mod o {1 << T_e.cb}) t) {T_e.W}) {T_e.W}\n'
                 f'      (Nat.mod e 64, Nat.div e 64)')
    else:
        ph_off = Wn
        FLD, ADD = 'NTree.fld', (lambda a, b: f'({a} + {b})')  # noqa: E731
        spw = T_sp.walk(f'k >>> {T_sp.cb - 4}')
        spo = f'((k % {1 << (T_sp.cb - 4)}) * 16 + g) * {T_sp.W}'
        rw = T_rec.walk(f'i >>> {T_rec.cb}')
        ro = f'(i % {1 << T_rec.cb}) * {T_rec.W}'
        ew = T_e.walk(f'o >>> {T_e.cb}')
        eline = (f'let e := NTree.fld {ew} (((o % {1 << T_e.cb}) + t) * {T_e.W}) {T_e.W}\n'
                 f'      (e % 64, e / 64)')
    desc = os.environ.get('DESC', f'the window classes of `{os.path.basename(classes)}`')
    head = f'''/-!
# Exported strip certificate `{p}` ((L3); generated by `search/strip_lean_export3.py`, do not edit)

{desc}: {"an explicit automaton (search/strip_split.py, search/strip_table_split.py), with the rotation coupling (`cpl`, `G`)" if os.environ.get("SKEL_TABLE") else "the nested cascade (search/strip_cascade_skel.py, total) of depth " + str(depth) + ", with the rotation coupling (`cpl`, `G`)" if CPL else "extension skeleton of depth " + str(depth) + " (up × down" + (", × the word automaton" if os.environ.get("WORDS") else "") + ")"} ({K} states),
exact potentials over `D = {D}`, slack η = {etaD}/{D}, level C = {C}/{D}.
{nv} numbered product vertices, {len(E)} edges; the data is in {len(sw.names)} shard modules.
'''
    fast_src = ''
    first_thm = f'set_option maxHeartbeats 0 in\ntheorem {p}_first : {p}T.checkFirst = true := by decide +kernel'
    if SYM:
        Wh_ = Wh
        T2 = '.toTabCert2' if CPL else ''
        sk_off = 16 * Wg
        first_thm = '-- (the first step is checked with the orbit data, below)'
        fast_src = f'''
/-! The orbit data (`GolDensity/StripSym`): the state maps `sS`, `sV`, `sSV = sS ∘ sV`, the images
`nS k g = sS n` etc. of the transitions `step k g = some n`, the letter and window masks, the
potentials and weights biased to natural numbers. -/

noncomputable def {p}Sym : SymData where
  K := {K}
  sS := fun k => NTree.rfld {spw} {ADD(spr, sk_off)} {Wk}
  sV := fun k => NTree.rfld {spw} {ADD(spr, sk_off + Wk)} {Wk}
  sSV := fun k => NTree.rfld {spw} {ADD(spr, sk_off + 2 * Wk)} {Wk}
  nS := fun k g => NTree.rfld {spw} {ADD(spo, Wn)} {Wk}
  nV := fun k g => NTree.rfld {spw} {ADD(spo, Wn + Wk)} {Wk}
  nSV := fun k g => NTree.rfld {spw} {ADD(spo, Wn + 2 * Wk)} {Wk}
  vm := fun a b => {fget(T_vm, "(a * 64 + b)")}
  tm := fun k => NTree.rfld {spw} {ADD(spr, mo)} 64
  bm := fun k => NTree.rfld {spw} {ADD(spr, mo + 64)} 64
  hN := fun i => NTree.rfld {rw} {ADD(ro, 61)} {Wh_}
  pN := fun k g => NTree.rfld {spw} {ADD(spo, ph_off)} {Wp}
  Bp := 2 ^ ({Wp} - 1)

theorem {p}_hN (i : ℕ) : {p}T.hv i = ({p}Sym.hN i : ℤ) - ((2 ^ ({Wh_} - 1) : ℕ) : ℤ) := NTree.fldZ_eq _ _ _
theorem {p}_pN (k g : ℕ) : {p}T.phi k g = ({p}Sym.pN k g : ℤ) - ({p}Sym.Bp : ℤ) := NTree.fldZ_eq _ _ _

/-- The state test (`{K}` states) and the vertex test on orbit representatives. -/
noncomputable def {p}St : ℕ → Bool := {p}T{T2}.stateOKS {p}Sym
noncomputable def {p}V : ℕ → Bool := {p}T.{"vertOKSC" if CPL else "vertOKS"} {p}Sym

set_option maxHeartbeats 0 in
theorem {p}_first : {p}T{T2}.checkFirstS {p}Sym = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_vlist : {p}T{T2}.vlistOK {p}Sym.vm = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_winsym : {p}T{T2}.winSymOK = true := by decide +kernel
'''
    elif FAST:
        wide_src = ''
        if WIDE:
            tl_ = 'Nat.add (Nat.mul q 8) c'
            hf_ = [f'fun k => NTree.rfld {spw} {ADD(spr, mo + 128 + j_ * Wq)} {Wq}' for j_ in range(4)]
            wide_src = f'''/-- The coupling in time on `3 × {w_}` blocks (`GolDensity/StripTimedWide`): the last {w_ - 1} columns that a state has read, and the function of the block. -/
noncomputable def {p}TW : TabCert2W where
  toTabCert2C := {p}T
  m := {w_ - 1}
  AX := {hf_[0]}
  AY := {hf_[1]}
  BX := {hf_[2]}
  BY := {hf_[3]}
  Θ := fun q c => NTree.fldZ {T_th.walk(f"Nat.shiftRight ({tl_}) {T_th.cb}")} (Nat.mul (Nat.mod ({tl_}) {1 << T_th.cb}) {T_th.W}) {T_th.W}

/-- The test that one letter pushes its column into the stored codes. -/
noncomputable def {p}Hi : ℕ → Bool := {p}TW.histOK {K}

'''
        fast_src = f'''
/-! The letter masks (`GolDensity/StripCheck3`): `{p}TM k`, `{p}BM k` the letters `d` with
`step k (topN d)`, resp. `step k (botN d)`, defined; `{p}VM a b` the letters of `vlist a b`. -/

noncomputable def {p}TM (k : ℕ) : ℕ := NTree.rfld {spw} {ADD(spr, mo)} 64
noncomputable def {p}BM (k : ℕ) : ℕ := NTree.rfld {spw} {ADD(spr, mo + 64)} 64
noncomputable def {p}VM (a b : ℕ) : ℕ := {fget(T_vm, "(a * 64 + b)")}

/-- The state test (`{K}` states) and the vertex test with masks. -/
noncomputable def {p}St : ℕ → Bool := {p}T{".toTabCert2" if CPL else ""}.stateOK {p}TM {p}BM

/-- The potentials and weights biased to natural numbers (`TabCert2.stepN`). -/
noncomputable def {p}HN (i : ℕ) : ℕ := NTree.rfld {rw} {ADD(ro, 61)} {Wh}
noncomputable def {p}PN (k g : ℕ) : ℕ := NTree.rfld {spw} {ADD(spo, ph_off)} {Wp}

theorem {p}_hN (i : ℕ) : {p}T.hv i = ({p}HN i : ℤ) - ((2 ^ ({Wh} - 1) : ℕ) : ℤ) := NTree.fldZ_eq _ _ _
theorem {p}_pN (k g : ℕ) : {p}T.phi k g = ({p}PN k g : ℤ) - ((2 ^ ({Wp} - 1) : ℕ) : ℤ) := NTree.fldZ_eq _ _ _

{wide_src}noncomputable def {p}V : ℕ → Bool := {p}T{"W.fastVertOKW" if WIDE else ".fastVertOK2C" if CPL else ".fastVertOK2"} {p}VM {p}TM {p}BM {K} {p}HN {p}PN

set_option maxHeartbeats 0 in
theorem {p}_vlist : {p}T{".toTabCert2" if CPL else ""}.vlistOK {p}VM = true := by decide +kernel
'''
    first_lit = ',\n    '.join('[' + ', '.join(f'({a}, {b})' for a, b in lst) + ']' for lst in first_lists)
    if TOTAL and CPL:     # total by construction: Sound by sound_total
        step_src = f'step := fun k g => some (match {FLD} {spw} ({spo}) {Wn} with | 0 => 0 | n + 1 => n)'
    else:
        step_src = f'step := fun k g => match {FLD} {spw} ({spo}) {Wn} with | 0 => none | n + 1 => some n'
    cpl_src = ''
    if CPL:
        cl_ = 'Nat.add (Nat.add (Nat.mul a 4096) (Nat.mul b 64)) d'
        cpl_src = (f'\n  cpl := fun a b d => NTree.fldZ {T_cpl.walk(f"Nat.shiftRight ({cl_}) {T_cpl.cb}")} '
                   f'(Nat.mul (Nat.mod ({cl_}) {1 << T_cpl.cb}) {T_cpl.W}) {T_cpl.W}')
        gl_ = 'Nat.add (Nat.add (Nat.mul w.1 4096) (Nat.mul w.2.1 64)) w.2.2'

        def gget(tb):
            return (f'NTree.fldZ {tb.walk(f"Nat.shiftRight ({gl_}) {tb.cb}")} '
                    f'(Nat.mul (Nat.mod ({gl_}) {1 << tb.cb}) {tb.W}) {tb.W}')
        fast_src += f'''
/-- The coupling functions (`G true`: the quarter turn, `G false`: the flip), in units of `1/D`. -/
noncomputable def {p}G : Bool → ℕ × ℕ × ℕ → ℤ := fun t w =>
  if w.1 < 64 ∧ w.2.1 < 64 ∧ w.2.2 < 64 then (if t then {gget(T_gr)} else {gget(T_gf)}) else 0
'''
        if TIMED:
            pl_ = 'Nat.add (Nat.add w.1 (Nat.mul w.2.1 8)) (Nat.mul w.2.2 64)'
            fast_src += f'''
/-- The coupling in time: a function of the `3 × 3` block, in units of `1/D`. -/
noncomputable def {p}Psi : ℕ × ℕ × ℕ → ℤ := fun w =>
  NTree.fldZ {T_ps.walk(f"Nat.shiftRight ({pl_}) {T_ps.cb}")} (Nat.mul (Nat.mod ({pl_}) {1 << T_ps.cb}) {T_ps.W}) {T_ps.W}
'''
    src = f'''import GolDensity.{("StripSymC" if CPL else "StripSym") if SYM else ("StripTimedWide" if WIDE else "StripCheck3C" if CPL else "StripCheck3") if FAST else "StripCheck2"}
import GolDensity.NatTableFast
{chr(10).join(f"import GolDensity.{n}" for n in sw.names)}

{head}This module holds the roots of the tables and the start checks; the vertex checks are in blocks
(`{mod}Blk*`), combined in `{mod}Edges`.
-/

namespace StripRegular

-- The data is `noncomputable def`: only the kernel reads it (`decide +kernel`), and compiled code
-- would store every literal again (the C file of a shard was 1.9x its source, 2026-12-11; inside a
-- `noncomputable section` Lean still compiles what it can).
{"".join(roots)}
-- (2026-12-19) a list literal of a few thousand entries exceeds the default recursion depth (512) when
-- elaborated (unit 190: StripBnd2First, 64 rows of up to 65 pairs)
set_option maxRecDepth 100000 in
def {p}First : List (List (ℕ × ℕ)) := [
    {first_lit}]

set_option maxRecDepth 100000 in
def {p}H1 : List ℤ := [{", ".join(str(R1[r]) for r in R1keys)}]

set_option maxRecDepth 100000 in
def {p}R1 : List (ℕ × ℕ × ℕ) := [{", ".join(f"({a}, {b}, {c_})" for a, b, c_ in R1keys)}]

noncomputable def {p}T : {"TabCert2C" if CPL else "TabCert2"} where
  D := {D}
  {step_src}
  phi := fun k g => NTree.fldZ {spw} {ADD(spo, ph_off)} {Wp}
  psi := fun _ => 0
  eta := {etaD}
  C := {C}
  vlist := fun a b =>
    let o := {fget(T_voff, "(a * 64 + b)")}
    (List.range ({fget(T_voff, "(a * 64 + b + 1)")} - o)).map fun t => {fget(T_ve, "(o + t)")}
  h1 := fun d0 _ _ => ({p}H1.zip {p}R1).foldr (fun e acc => if e.2.1 = d0 then e.1 else acc) 0
  R1 := {p}R1
  nv := {nv}
  key := fun i => {FLD} {rw} ({ro}) 61
  hv := fun i => NTree.fldZ {rw} {ADD(ro, 61)} {Wh}
  succ := fun i =>
    let o := {FLD} {rw} {ADD(ro, 61 + Wh)} {Wo}
    (List.range ({FLD} {rw} {ADD(ro, 61 + Wh + Wo)} {Wd})).map fun t =>
      {eline}
  first := fun n => {p}First.getD n []{cpl_src}

set_option maxHeartbeats 0 in
theorem {p}_start : {p}T.checkStart = true := by decide +kernel

{first_thm}
{fast_src}
end StripRegular
'''
    open(os.path.join(outdir, f'{mod}.lean'), 'w').write(src)

    def block_files(n, pred, ptype, fprefix, tprefix):
        """Block files fprefix<fi> checking `pred` on [0, n), each proving UpTo lo -> UpTo hi."""
        nb = -(-n // BLOCK)
        files = -(-nb // PER_FILE)
        for fi in range(files):
            b0, b1 = fi * PER_FILE, min(nb, (fi + 1) * PER_FILE)
            thms, chain = [], []
            for b in range(b0, b1):
                lo, hi = b * BLOCK, min(n, (b + 1) * BLOCK)
                thms.append(f'set_option maxHeartbeats 0 in\ntheorem {tprefix}_blk{b} : '
                            f"(List.range' {lo} {hi - lo}).all {pred} = true := by decide +kernel")
                chain.append(f'  have h{hi} : TabCert2.UpTo {pred} {hi} := TabCert2.upTo_block h{lo} {tprefix}_blk{b}')
            lo, hi = b0 * BLOCK, min(n, b1 * BLOCK)
            open(os.path.join(outdir, f'{fprefix}{fi}.lean'), 'w').write(f'''import GolDensity.{mod}

{head}{ptype} checks, blocks {b0} to {b1 - 1} of {BLOCK} {'vertices' if ptype == 'Vertex' else 'states'}.
-/

namespace StripRegular

{chr(10).join(thms)}

theorem {tprefix}_upTo{fi} (h{lo} : TabCert2.UpTo {pred} {lo}) : TabCert2.UpTo {pred} {hi} := by
{chr(10).join(chain)}
  exact h{hi}

end StripRegular
''')
        chain = [f'  have h0 : TabCert2.UpTo {pred} 0 := TabCert2.upTo_zero _']
        for fi in range(files):
            lo, hi = fi * PER_FILE * BLOCK, min(n, (fi + 1) * PER_FILE * BLOCK)
            chain.append(f'  have h{hi} : TabCert2.UpTo {pred} {hi} := {tprefix}_upTo{fi} h{lo}')
        return nb, files, [f'import GolDensity.{fprefix}{fi}' for fi in range(files)], chain

    if FAST:
        if CPL and SYM:   # the edges theorem needs cplSymOK (rows in the window-check files): in Final
            edges_thm = ''
        elif WIDE:
            edges_thm = (f'theorem {p}_edges : EdgesX {p}TW.cert {p}TW.tau :=\n'
                         f'  TabCert2W.edges_of_fastW (T := {p}TW) (by decide) {p}_start {p}_first {p}_hN {p}_pN {p}_vlist {p}_supTo {p}_upTo')
        elif CPL:
            edges_thm = (f'theorem {p}_edges : EdgesW {p}T.cert :=\n'
                         f'  TabCert2C.edges_of_fast2C (by decide) {p}_start {p}_first {p}_hN {p}_pN {p}_vlist {p}_supTo {p}_upTo')
        elif SYM:
            edges_thm = (f'theorem {p}_edges : Edges ({p}T.certS {p}Sym) :=\n'
                         f'  TabCert2.edges_of_sym (by decide) (by decide) {p}_start {p}_first {p}_hN {p}_pN {p}_vlist\n'
                         f'    {p}_winsym {p}_supTo {p}_upTo')
        else:
            edges_thm = (f'theorem {p}_edges : Edges {p}T.cert :=\n'
                         f'  TabCert2.edges_of_fast2 (by decide) {p}_start {p}_first {p}_hN {p}_pN {p}_vlist {p}_supTo {p}_upTo')
        nb, files, imports, chain = block_files(nv, f'{p}V', 'Vertex', f'{mod}Blk', p)
        nsb, sfiles, simports, schain = block_files(K, f'{p}St', 'State', f'{mod}SBlk', f'{p}s')
        hist_thm = ''
        if WIDE:
            _, _, himports, hchain = block_files(K, f'{p}Hi', 'History', f'{mod}HBlk', f'{p}h')
            simports = simports + himports
            hist_thm = f'''theorem {p}_histUpTo : TabCert2.UpTo ({p}TW.histOK {K}) {K} := by
{chr(10).join(hchain)}
  exact h{K}

'''
        open(os.path.join(outdir, f'{mod}Edges.lean'), 'w').write(f'''{chr(10).join(imports + simports)}

{head}The block checks combined: `{p}_edges` is `StripRegular.Edges` for the certificate.
-/

namespace StripRegular

theorem {p}_upTo : TabCert2.UpTo {p}V {p}T.nv := by
{chr(10).join(chain)}
  exact h{nv}

theorem {p}_supTo : TabCert2.UpTo {p}St {K} := by
{chr(10).join(schain)}
  exact h{K}

{hist_thm}{edges_thm}

end StripRegular
''')
        log(f'{mod}: {len(sw.names)} shards, {nb} vertex blocks in {files} files, {nsb} state blocks in {sfiles} files')
        if CPL:
            coupled_final(p, mod, outdir, head, int(cplL.max()), Wp, SYM, etaD=etaD, D=D,
                      fs=(sk, inner_ if os.environ.get('WORDS') else sk, FP_, UP_, DN_, W_) if FORBID_ else None, timed=TIMED, wide=K if WIDE else 0)
        return
    nb, files, imports, chain = block_files(nv, f'{p}T.vertOK', 'Vertex', f'{mod}Blk', p)
    open(os.path.join(outdir, f'{mod}Edges.lean'), 'w').write(f'''{chr(10).join(imports)}

{head}The block checks combined: `{p}_edges` is `StripRegular.Edges` for the certificate.
-/

namespace StripRegular

theorem {p}_upTo : TabCert2.UpTo {p}T.vertOK {p}T.nv := by
{chr(10).join(chain)}
  exact h{nv}

theorem {p}_edges : Edges {p}T.cert :=
  TabCert2.edges_of_vert {p}T (by decide) {p}_start {p}_first {p}_upTo

end StripRegular
''')
    log(f'{mod}: {len(sw.names)} shards, {nb} blocks in {files} files')


def timed_final(p, mod, outdir, head, cmax, Wp, etaD, D, wide=0):
    """(2026-12-26) the window checks of a certificate with a coupling in time (coupling terms, maximum, every window of a pair (x, life x) listed; 8 first letters a file)
    and the bound for every oscillator."""
    files = []
    for f0 in range(0, 64, 8):
        rows = [f'''set_option maxHeartbeats 0 in
theorem {p}_cpl{a0} : {p}T.cplRowT {p}G {p}Psi {a0} = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_cov{a0} : coverRow {p}T.vlist {a0} = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_cmax{a0} : {p}T.cplMaxRow {cmax} {a0} = true := by decide +kernel''' for a0 in range(f0, f0 + 8)]
        fn = f'{mod}BlkW{f0 // 8}'
        files.append(fn)
        open(os.path.join(outdir, f'{fn}.lean'), 'w').write(f'''import GolDensity.{mod}
import GolDensity.StripTimed

{head}Window checks for the first letters {f0}..{f0 + 7}: coupling terms with the coupling in time, the coupling maximum, and
every window of a pair `(x, life x)` in the lists.
-/

namespace StripRegular

{(chr(10) + chr(10)).join(rows)}

end StripRegular
''')
    rows64 = lambda nm: ', '.join(f'{p}_{nm}{a0}' for a0 in range(64))  # noqa: E731
    start = f'TabCert2W.density_timedW {p}TW (by decide)' if wide else f'TabCert2C.density_timed (T := {p}T) (by decide)'
    cert = f'{p}TW' if wide else f'{p}T'                    # the certificate that the theorem speaks of (2026-12-27: the last rewrite of Osc2Final looked for the other one)
    hist = f'(K := {wide}) (by norm_num) {p}_histUpTo ' if wide else ''
    thb = '(fun _ _ => NTree.fldZ_abs _ _ _ (by norm_num)) ' if wide else ''
    imports = '\n'.join(f'import GolDensity.{fn}' for fn in [mod + 'Edges'] + files)
    open(os.path.join(outdir, f'{mod}Final.lean'), 'w').write(f'''{imports}
import GolDensity.StripTotal
import GolDensity.StripTimed

{head}The window checks combined, and the density bound for every oscillator (the skeleton is total: `sound_total`).
-/

namespace StripRegular

theorem {p}_cplOK : ∀ a < 64, {p}T.cplRowT {p}G {p}Psi a = true := fun a ha => by
  interval_cases a
  exacts [{rows64('cpl')}]

theorem {p}_cover : ∀ a < 64, coverRow {p}T.vlist a = true := fun a ha => by
  interval_cases a
  exacts [{rows64('cov')}]

theorem {p}_cmax : {p}T.cplMaxOK {cmax} = true :=
  all_range_of_forall _ 64 fun a ha => by
    interval_cases a
    exacts [{rows64('cmax')}]

/-- **Every oscillator, of any period**, has phase-averaged density eventually at most `1/2 + {etaD}/(2·{D})`. -/
theorem oscillator_density_{p} (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ({etaD} : ℝ) / (2 * {D}) + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := {start} {p}_edges (sound_total _ _ (fun _ _ => rfl)) {hist}{p}G {p}Psi {p}_cplOK {p}_cover
    {cmax} {p}_cmax (2 ^ ({Wp} - 1)) (fun _ _ => NTree.fldZ_abs _ _ _ (by norm_num))
    (fun _ => by show |((0 : ℤ) : ℝ)| ≤ 2 ^ ({Wp} - 1); norm_num) {thb}p hp x hx ε hε
  refine ⟨N, fun n hn v => (hN n hn v).trans (le_of_eq ?_)⟩
  have hη : {cert}.eta = {etaD} := rfl
  have hD : {cert}.D = {D} := rfl
  rw [hη, hD]; norm_num

end StripRegular
''')
    log(f'{mod}Final: {len(files)} window-check files, for every period')


def coupled_final(p, mod, outdir, head, cmax, Wp, sym=False, etaD=0, D=1, fs=None, timed=False, wide=0):
    """(2026-12-14, C-d) the window checks of a coupled certificate (coupling terms in g form, closure under
    the generators, the coupling maximum; 16 first letters a file), the density bound, and with ALL_ADM=1
    the admissibility split with an empty Y and the theorem for every period-2 configuration."""
    if timed:
        return timed_final(p, mod, outdir, head, cmax, Wp, etaD, D, wide)
    wfiles = []
    for f0 in range(0, 64, 16):
        rows = []
        for a0 in range(f0, f0 + 16):
            rows.append(f'''set_option maxHeartbeats 0 in
theorem {p}_cpl{a0} : {p}T.cplRow {p}G {a0} = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_cls{a0} : closedGenRow {p}T.vlist {a0} = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_cmax{a0} : {p}T.cplMaxRow {cmax} {a0} = true := by decide +kernel''' + (f'''

set_option maxHeartbeats 0 in
theorem {p}_csym{a0} : {p}T.cplSymRow {a0} = true := by decide +kernel''' if sym else ''))
        fn = f'{mod}BlkW{f0 // 16}'
        wfiles.append(fn)
        open(os.path.join(outdir, f'{fn}.lean'), 'w').write(f'''import GolDensity.{mod}

{head}Window checks for the first letters {f0}..{f0 + 15}: coupling terms, closure under the generators,
the coupling maximum.
-/

namespace StripRegular

{chr(10).join(rows)}

end StripRegular
''')
    afiles = []
    if os.environ.get('ALL_ADM'):
        for f0 in range(0, 64, 8):
            rows = [f'''set_option maxHeartbeats 0 in
theorem {p}_split{a0} : splitRow (fun _ _ => []) {p}T.vlist {a0} = true := by decide +kernel''' for a0 in range(f0, f0 + 8)]
            fn = f'{mod}Adm{f0 // 8}'
            afiles.append(fn)
            open(os.path.join(outdir, f'{fn}.lean'), 'w').write(f'''import GolDensity.{mod}
import GolDensity.StripSplit

{head}Every admissible window with first letter {f0}..{f0 + 7} is in the window lists.
-/

namespace StripRegular

{chr(10).join(rows)}

end StripRegular
''')
    rows64 = lambda nm: ', '.join(f'{p}_{nm}{a0}' for a0 in range(64))  # noqa: E731
    imports = '\n'.join(f'import GolDensity.{fn}' for fn in [mod + 'Edges'] + wfiles + afiles)
    final = ''
    bound_txt = '' if etaD == 0 else f' + {etaD}/(2·{D})'
    bound_lean = '' if etaD == 0 else f' + ({etaD} : ℝ) / (2 * {D})'
    if afiles:
        final = f'''
theorem {p}_split : ∀ a < 64, splitRow (fun _ _ => []) {p}T.vlist a = true := fun a ha => by
  interval_cases a
  exacts [{rows64('split')}]

/-- **Every period-2 configuration** has phase-averaged density eventually at most `1/2{bound_txt}`. -/
theorem period2_density_{p} (x : Config) (hx : life (life x) = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2{bound_lean} + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := {p}_density x (winOK_of_split _ _ {p}_split x hx (fun _ _ => rfl)) ε hε
  refine ⟨N, fun n hn v => (hN n hn v).trans (le_of_eq ?_)⟩
  have hη : {p}T.eta = {etaD} := rfl
  have hD : {p}T.D = {D} := rfl
  rw [hη, hD]; norm_num
'''
    sym_src, dens_head = '', f'TabCert2C.density {p}T (by decide) {p}_edges'
    if sym:
        sym_src = f'''
theorem {p}_cplsym : {p}T.cplSymOK = true :=
  all_range_of_forall _ 64 fun a ha => by
    interval_cases a
    exacts [{rows64('csym')}]

theorem {p}_edges : EdgesW ({p}T.certSC {p}Sym) :=
  TabCert2C.edges_of_symC (by decide) (by decide) {p}_start {p}_first {p}_hN {p}_pN {p}_vlist {p}_winsym
    {p}_cplsym {p}_supTo {p}_upTo
'''
        dens_head = f'TabCert2C.density_sym (T := {p}T) (S := {p}Sym) (by decide) {p}_edges'
    sound_term = '(sound_total _ _ (fun _ _ => rfl))'
    if fs is not None:
        # (2026-12-19) the pruned skeleton rejects: its soundness from search/strip_lean_forbid_sound.py
        import strip_lean_forbid_sound as _FS
        _FS.emit(p, p, *fs, outdir, log=log)
        imports += f'\nimport GolDensity.Strip{p}FSound'
        sound_term = f'{p}F_sound'
    open(os.path.join(outdir, f'{mod}Final.lean'), 'w').write(f'''{imports}
{"import GolDensity.StripSplit" if afiles else ""}
import GolDensity.StripTotal

{head}The window checks combined, and the density bound (the skeleton is total: `sound_total`).
-/

namespace StripRegular

theorem {p}_cplOK : {p}T.cplOK {p}G = true :=
  all_range_of_forall _ 64 fun a ha => by
    interval_cases a
    exacts [{rows64('cpl')}]

theorem {p}_closed : closedGen {p}T.vlist = true :=
  all_range_of_forall _ 64 fun a ha => by
    interval_cases a
    exacts [{rows64('cls')}]

theorem {p}_cmax : {p}T.cplMaxOK {cmax} = true :=
  all_range_of_forall _ 64 fun a ha => by
    interval_cases a
    exacts [{rows64('cmax')}]
{sym_src}
/-- **The density bound of `{p}`**: every configuration whose windows all lie in the window lists of
`{p}T` has phase-averaged density eventually at most `1/2`. -/
theorem {p}_density (x : Config) (hx : WinOK {p}T.vlist x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (({p}T.eta : ℤ) : ℝ) / (2 * {p}T.D) + ε :=
  {dens_head} {sound_term} {p}G {p}_cplOK {p}_closed
    {cmax} {p}_cmax (2 ^ ({Wp} - 1)) (fun _ _ => NTree.fldZ_abs _ _ _ (by norm_num))
    (fun _ => by show |((0 : ℤ) : ℝ)| ≤ 2 ^ ({Wp} - 1); norm_num) x hx
{final}
end StripRegular
''')
    log(f'{mod}Final: {len(wfiles)} window-check files{", " + str(len(afiles)) + " admissibility files" if afiles else ""}')


if __name__ == '__main__':
    a = sys.argv[1:]
    main(a[0], a[1], a[2], a[3], *(int(x) for x in a[4:5]))
