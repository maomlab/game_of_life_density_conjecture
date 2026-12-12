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
the window masks, state blocks StripNAMESBlk<n>)"""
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


def main(name, classes, cert, outdir, depth=4):
    p, mod = name, f'Strip{name}'
    z = np.load(cert)
    phiD, D = z['phiD'].astype(np.int64), int(z['D'])
    W_ = S.window_set('classes:' + classes)
    sk = S.with_words_env(S.product_skeleton(S.extension_skeleton(W_, depth, 'up'),
                                             S.extension_skeleton(W_, depth, 'down')))
    tab = S.skeleton_table(sk).astype(np.int64)
    K = sk.K
    assert K == phiD.shape[0] and K < 2 ** 24
    os.environ['PRODUCT_NOTRIM'] = '1'
    PA = S.build_product_arrays(W_, sk)
    TOP, BOT = S._topbot()
    log(f'{len(W_)} windows, K {K}, {PA.nverts} vertices, {len(PA.src)} edges')
    nverts = PA.nverts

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
        ts, tv = SY.vertex_maps(PA, ss, sv)
        log(f'SYM: phi symmetrized, D {D}')

    # potentials: shortest paths from the start (eta = 0), as strips.lean_form
    st = PA.kind == 0                        # (int32 indices: the A3 product has 1.5e9 edges)
    s, t, c = PA.src[st], PA.dst[st], PA.c[st]
    chi = PA.chi[st].astype(np.int64)
    w = phiD[PA.kk[st], BOT[c]] - phiD[PA.k[st], TOP[c]] - np.where(chi != 127, chi * D, 0)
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
        T_sp = Table(f'{p}SP', flds + [(tmask, 64), (bmask, 64)])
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
    for tb in (T_voff, T_ve, T_sp, T_rec, T_e) + ((T_vm,) if FAST else ()):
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

{desc}: extension skeleton of depth {depth} (up × down{", × the word automaton" if os.environ.get("WORDS") else ""}, {K} states),
exact potentials over `D = {D}`, slack η = 0, level C = {C}/{D}.
{nv} numbered product vertices, {len(E)} edges; the data is in {len(sw.names)} shard modules.
'''
    fast_src = ''
    first_thm = f'set_option maxHeartbeats 0 in\ntheorem {p}_first : {p}T.checkFirst = true := by decide +kernel'
    if SYM:
        Wh_ = Wh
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
noncomputable def {p}St : ℕ → Bool := {p}T.stateOKS {p}Sym
noncomputable def {p}V : ℕ → Bool := {p}T.vertOKS {p}Sym

set_option maxHeartbeats 0 in
theorem {p}_first : {p}T.checkFirstS {p}Sym = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_vlist : {p}T.vlistOK {p}Sym.vm = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_winsym : {p}T.winSymOK = true := by decide +kernel
'''
    elif FAST:
        fast_src = f'''
/-! The letter masks (`GolDensity/StripCheck3`): `{p}TM k`, `{p}BM k` the letters `d` with
`step k (topN d)`, resp. `step k (botN d)`, defined; `{p}VM a b` the letters of `vlist a b`. -/

noncomputable def {p}TM (k : ℕ) : ℕ := NTree.rfld {spw} {ADD(spr, mo)} 64
noncomputable def {p}BM (k : ℕ) : ℕ := NTree.rfld {spw} {ADD(spr, mo + 64)} 64
noncomputable def {p}VM (a b : ℕ) : ℕ := {fget(T_vm, "(a * 64 + b)")}

/-- The state test (`{K}` states) and the vertex test with masks. -/
noncomputable def {p}St : ℕ → Bool := {p}T.stateOK {p}TM {p}BM

/-- The potentials and weights biased to natural numbers (`TabCert2.stepN`). -/
noncomputable def {p}HN (i : ℕ) : ℕ := NTree.rfld {rw} {ADD(ro, 61)} {Wh}
noncomputable def {p}PN (k g : ℕ) : ℕ := NTree.rfld {spw} {ADD(spo, ph_off)} {Wp}

theorem {p}_hN (i : ℕ) : {p}T.hv i = ({p}HN i : ℤ) - ((2 ^ ({Wh} - 1) : ℕ) : ℤ) := NTree.fldZ_eq _ _ _
theorem {p}_pN (k g : ℕ) : {p}T.phi k g = ({p}PN k g : ℤ) - ((2 ^ ({Wp} - 1) : ℕ) : ℤ) := NTree.fldZ_eq _ _ _

noncomputable def {p}V : ℕ → Bool := {p}T.fastVertOK2 {p}VM {p}TM {p}BM {K} {p}HN {p}PN

set_option maxHeartbeats 0 in
theorem {p}_vlist : {p}T.vlistOK {p}VM = true := by decide +kernel
'''
    first_lit = ',\n    '.join('[' + ', '.join(f'({a}, {b})' for a, b in lst) + ']' for lst in first_lists)
    src = f'''import GolDensity.{"StripSym" if SYM else "StripCheck3" if FAST else "StripCheck2"}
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
def {p}First : List (List (ℕ × ℕ)) := [
    {first_lit}]

def {p}H1 : List ℤ := [{", ".join(str(R1[r]) for r in R1keys)}]

def {p}R1 : List (ℕ × ℕ × ℕ) := [{", ".join(f"({a}, {b}, {c_})" for a, b, c_ in R1keys)}]

noncomputable def {p}T : TabCert2 where
  D := {D}
  step := fun k g => match {FLD} {spw} ({spo}) {Wn} with | 0 => none | n + 1 => some n
  phi := fun k g => NTree.fldZ {spw} {ADD(spo, ph_off)} {Wp}
  psi := fun _ => 0
  eta := 0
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
  first := fun n => {p}First.getD n []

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
        if SYM:
            edges_thm = (f'theorem {p}_edges : Edges ({p}T.certS {p}Sym) :=\n'
                         f'  TabCert2.edges_of_sym (by decide) (by decide) {p}_start {p}_first {p}_hN {p}_pN {p}_vlist\n'
                         f'    {p}_winsym {p}_supTo {p}_upTo')
        else:
            edges_thm = (f'theorem {p}_edges : Edges {p}T.cert :=\n'
                         f'  TabCert2.edges_of_fast2 (by decide) {p}_start {p}_first {p}_hN {p}_pN {p}_vlist {p}_supTo {p}_upTo')
        nb, files, imports, chain = block_files(nv, f'{p}V', 'Vertex', f'{mod}Blk', p)
        nsb, sfiles, simports, schain = block_files(K, f'{p}St', 'State', f'{mod}SBlk', f'{p}s')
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

{edges_thm}

end StripRegular
''')
        log(f'{mod}: {len(sw.names)} shards, {nb} vertex blocks in {files} files, {nsb} state blocks in {sfiles} files')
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


if __name__ == '__main__':
    a = sys.argv[1:]
    main(a[0], a[1], a[2], a[3], *(int(x) for x in a[4:5]))
