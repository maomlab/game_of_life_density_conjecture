"""Lean form of an exact certificate for strips with a third generation (2026-12-27, ROADMAP P.4): the records of GolDensity/StripMarkedPack.lean (`MPack`) and the modules that check them.

From the certificate, the table and the windows (read as search/marked_check.py reads them) csrc/marked_lean.c makes the vertices that Lean's test asks for, up to the flip, and their potentials.
States get new numbers: the start, those with at most 17 entries, then those with 64.  Modules, all in OUTDIR:
  StripNAMED<k>   the records, in shards of SHARD_MB;
  StripNAME       the trees over them and the certificate `NAME : MPack`, with the small tests;
  StripNAMES<k>, StripNAMEW<k>, StripNAMEV<k>   blocks of states, of pairs of column letters, of vertices;
  StripNAMEA<k>   only for all windows: the set contains every window that a pair (x, F(x)) can show (GolDensity/StripMarkedAll.lean);
  StripNAMET<k>   only with ties on four columns (GolDensity/StripTiesFast.lean): their records, `NAMEX : TPack`, by windows; the vertices then take `fVert4`;
  StripNAMEFinal  the blocks together and the density bound; for all windows also `oscillator_density_NAME`, which assumes nothing but a period.
NAME.manifest.json lists them in the order in which they can be checked.

With ROWS=1 (GolDensity/StripTiesRows.lean, for certificates of 1e9 rows and more) the rows are in no table: every block of vertices holds its own, csrc/marked_lean.c writes these modules, and
nothing here holds a row in memory.  With VLATER=1 too, the modules StripNAMEV<k> are left out; `bin/marked_lean WORK rows NAME OUTDIR FIRST LAST VBLOCK PER` writes those of a part.  The manifest's `make` tells a lean-blocks
unit to do so block by block (keep WORK_PREFIX.vkey, .vh and .table on a folder that the jobs see).

With BLOCKS=1 (GolDensity/StripBlocks.lean, StripRepeat.lean, 2026-12-31) the kernel tests the rows of many vertices at once: csrc/marked_blocks.c numbers the vertices by the last letters of their states and writes
the blocks, about LETTERS letters a module (default 1e6), at most BPER blocks a theorem (default 16).  The numbers of the shards and the blocks stand in binary files next to the
modules (GolDensity/LoadNats.lean, StripLoad.lean).  VLATER=1 as above, with `bin/marked_blocks WORK blocks NAME OUTDIR FIRST LAST BPER`.

usage: marked_lean_export.py CERT.exact.npz TABLE.npz SECTOR.npy|all WORK_PREFIX OUTDIR|- NAME [PART.npz]      env LOG2CAP=26, MAXSW=3000, SHARD_MB=32, SBLOCK, WBLOCK, VBLOCK (numbers a block), PER (theorems a block)"""
import hashlib
import json
import os
import struct
import subprocess
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import marked_check as MC                  # noqa: E402
import strip_lean_export3 as X3            # noqa: E402

E = os.environ
say, ROOT = MC.say, MC.ROOT
X3.CHUNK_BITS = int(E.get('CHUNK_BITS', '20480'))
NENT = 17                                  # entries of a short state record


def renumber(tab, kind, silent):
    """kinds of the Lean form, and the new order of the states"""
    kind = kind.astype(np.int64).copy()
    leads = np.where(tab >= 0, kind[np.maximum(tab, 0)], 1)
    kind[(kind == 0) & (tab[:, 16:] < 0).all(1) & (leads == 1).all(1) & (np.arange(len(tab)) > 0)] = 4
    kind[0] = 5
    assert not (tab == 0).any() and ((kind == 2) | (kind == 3))[silent].all() and not silent[(kind != 2) & (kind != 3)].any()
    n = (tab >= 0).sum(1)
    want = np.array([64, 48, 2, 17, 16, 16])
    assert (n == want[kind]).all(), 'a state of its kind does not have all its entries'
    order = np.concatenate([[0], 1 + np.flatnonzero(np.isin(kind[1:], [2, 3, 4])), np.flatnonzero(np.isin(kind, [0, 1]))])
    assert len(order) == len(tab)
    return kind, order


class Records(X3.Table):
    """a table of records whose fields are given as matrices (records x fields of one width)"""

    def __init__(self, name, parts, cb=None):
        self.name, self.parts, self.n = name, parts, len(parts[0][0])
        self.W = sum(a.shape[1] * w for a, w in parts)
        for a, w in parts:
            assert int(a.min()) >= 0 and int(a.max()) < 1 << w, (name, w)
        self.cb = max(0, (max(1, X3.CHUNK_BITS // self.W)).bit_length() - 1) if cb is None else cb
        self.shape()

    def shape(self):
        self.nch = max(1, -(-self.n // (1 << self.cb)))
        self.bits = (self.nch - 1).bit_length()
        self.M = 1 << max(self.bits - 1, 0)

    def rows(self, lo, hi):
        out = []
        for a, w in self.parts:
            x = a[lo:hi].astype(np.uint64)
            out.append(((x[:, :, None] >> np.arange(w, dtype=np.uint64)) & np.uint64(1)).astype(np.uint8).reshape(hi - lo, -1))
        return np.concatenate(out, axis=1)

    def chunks(self):
        s = 1 << self.cb
        batch = max(1, (1 << 24) // (s * self.W))
        for c0 in range(0, self.nch, batch):
            c1 = min(self.nch, c0 + batch)
            bits = self.rows(c0 * s, min(self.n, c1 * s))
            pad = (c1 - c0) * s - len(bits)
            if pad:
                bits = np.concatenate([bits, np.zeros((pad, self.W), dtype=np.uint8)])
            for i, r in enumerate(np.packbits(bits.reshape(c1 - c0, -1), axis=1, bitorder='little')):
                yield c0 + i, int.from_bytes(r.tobytes(), 'little')

    def read(self, i):
        """the record i, as a Lean term"""
        return f'NTree.rfld ({walk(self, f"(Nat.shiftRight {i} {self.cb})")}) (Nat.mul (Nat.mod {i} {1 << self.cb}) {self.W}) {self.W}'


class Vertices(Records):
    """the vertices {a, b} with their potentials: the files .vkey and .vh of csrc/marked_lean.c, read piece by piece (as whole arrays they took some 56 bytes a vertex, 100 GB at 2e9 vertices)"""

    def __init__(self, name, key, h, cb):
        self.name, self.key, self.h, self.n, self.W, self.cb = name, key, h, len(key), 96, cb
        assert len(h) == self.n and largest(h) < 1 << 47, 'potentials too large; SCALE=1 if the certificate has no open images'
        self.shape()

    def rows(self, lo, hi):
        key, h = np.asarray(self.key[lo:hi]), np.asarray(self.h[lo:hi])
        self.parts = [(np.stack([key >> np.uint64(25), key & np.uint64(0x1FFFFFF)], 1), 24), ((h + (1 << 47))[:, None], 48)]
        assert int(self.parts[0][0].max()) < 1 << 24
        return super().rows(0, hi - lo)


def largest(h, piece=1 << 24):
    """the largest absolute value, piece by piece"""
    return max(max(int(h[i:i + piece].max()), -int(h[i:i + piece].min())) for i in range(0, len(h), piece))


def walk(t, i):
    """the chunk i of a table, as a Lean term.  The kernel evaluates i first (SEQN): the walk down the tree then gets a number and not a term that it would evaluate on
    every level, and the cache holds the chunk under that number (2026-12-30: 2.2 times faster on a block of vertices, 1.6 on states)"""
    return f'{t.seq} (fun q => {t.name}.rwalk {t.M} q) {i}'


SEQN = """/-- `F e`, with `e` evaluated first: `F` gets a literal. -/
noncomputable def {} (F : ℕ → ℕ) (e : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => F n) (Nat.add e 1)

"""


def in_chunks(n):
    """places for lists of n[i] records, in order, none of them across the border of a chunk of 2^cb: places, their number, cb"""
    cb = max(9, (int(n.max()) - 1).bit_length())
    cum = np.concatenate([[0], np.cumsum(n)])
    off, i, c = np.empty(len(n), dtype=np.int64), 0, 0
    while i < len(n):
        j = int(np.searchsorted(cum, cum[i] + (1 << cb), side='right')) - 1
        off[i:j] = cum[i:j] - cum[i] + (c << cb)
        i, c = j, c + 1
    return off, int(off[-1] + n[-1]), cb


class DataShards(X3.ShardWriter):
    """the shards with their numbers in a file of their own, NAME.bin, that `load_nats` reads (GolDensity/LoadNats.lean): 30 to 100 times faster than text"""

    def __init__(self, outdir, mod):
        super().__init__(outdir, mod)
        self.text, self.bin, self.hash = [], None, None

    def _open(self):
        self.k += 1
        self.names.append(f'{self.mod}D{self.k}')
        self.f = open(os.path.join(self.outdir, self.names[-1] + '.lean'), 'w')
        self.bin, self.hash, self.text, self.size = open(os.path.join(self.outdir, self.names[-1] + '.bin'), 'wb'), hashlib.sha256(), [], 0

    def write(self, text, boundary=False):
        if self.f is None or (boundary and self.size > X3.SHARD_MB * 1e6):
            self.close()
            self._open()
        head, _, digits = text.partition(' : ℕ := 0x')
        if not digits:
            self.text.append(text)
            return
        nm, digits = head.removeprefix('noncomputable def ').encode(), digits.strip()
        v = bytes.fromhex('0' * (len(digits) & 1) + digits)[::-1]
        b = struct.pack('<QQ', len(nm), len(v)) + nm + bytes(-len(nm) % 8) + v + bytes(-len(v) % 8)
        self.bin.write(b)
        self.hash.update(b)
        self.size += len(b)

    def close(self):
        if self.f is not None:
            self.bin.close()
            self.f.write(f'import GolDensity.NatTableFast\nimport GolDensity.LoadNats\n\n/-! Data shard {self.k} of `{self.mod}` (generated by `search/marked_lean_export.py`, do not edit); sha256 of the data file {self.hash.hexdigest()}. -/\n\n'
                         f'namespace StripRegular\n\nload_nats "{self.names[-1]}.bin"\n\n' + ''.join(self.text) + '\nend StripRegular\n')
            self.f.close()
            self.f = None


class Windows(Records):
    """one chunk for every window of the set, none for the others"""

    def __init__(self, name, win, pay, first):
        self.name, self.win, self.pay, self.first, self.cb, self.n = name, win, pay, first, 0, 1 << 18
        self.shape()

    def chunks(self):
        for w in range(1 << 18):
            x = 0
            if self.win[w]:
                p = self.pay[w].astype('<u8').view(np.uint8).reshape(512, 8)
                assert not p[:, 6:].any()
                f = ((self.first[w].astype(np.uint64)[:, None] >> np.arange(28, dtype=np.uint64)) & np.uint64(1)).astype(np.uint8).ravel()
                x = int.from_bytes(p[:, :6].tobytes(), 'little') | int.from_bytes(np.packbits(f, bitorder='little').tobytes(), 'little') << 24576
            yield w, x


def main():
    cert, table, sector, work, out, name = sys.argv[1:7]
    Records.seq = name + 'seq'
    if out != '-':
        os.makedirs(out, exist_ok=True)
    Z, T = np.load(cert), np.load(table)
    tab, silent, scale = T['tab'], (T['last'] >> 20 & 1) == 1, int(E.get('SCALE', '840'))      # 840: images that the certificate leaves open take equal shares; 1 if there are none
    phi, D, eta = Z['PHI'].astype(np.int64), int(Z['D']) * scale, int(Z['eta_num']) * scale
    if len(sys.argv) > 7:
        phi = MC.carried(phi, np.load(sys.argv[7])['tab'], tab)
    assert eta >= 0
    win = MC.read_windows(sector)                            # by x | y << 9
    kind, order = renumber(tab, T['kind'], silent)
    flip = MC.check_flip(tab, silent, T['kind'], phi)
    assert (flip >= 0).all(), 'states that no word reaches'
    inf = MC.letters_behind(tab, silent)
    many = E.get('BLOCKS') == '1'
    if many:                                                 # by classes: the last three letters and the kind, the older letters first
        cls, short_ = (inf >> 6) << 9 | (inf & 63) << 3 | kind, 1 + int(np.isin(kind[1:], [2, 3, 4]).sum())
        order = np.concatenate([order[:1]] + [o[np.argsort(cls[o], kind='stable')] for o in (order[1:short_], order[short_:])])
    wt, n, _ = MC.weights(win, Z, int(Z['D']), int(Z['eta_num']), scale)
    say(f'{int(win.sum())} windows, {n} blocks, {len(tab)} states by kind {np.bincount(kind)}, D = {D}, eta = {eta}')

    # the same in the numbers of the Lean form
    new = np.empty(len(tab), dtype=np.int64)
    new[order] = np.arange(len(tab))
    tab = np.where(tab >= 0, new[np.maximum(tab, 0)], -1)[order]
    kind, inf, phi, flip = kind[order], inf[order], phi[order] * scale, new[flip[order]]
    w = np.arange(1 << 18)
    a, b, c = w >> 12, w >> 6 & 63, w & 63
    code = (a & 7) | (b & 7) << 3 | (c & 7) << 6 | ((a >> 3) | (b >> 3) << 3 | (c >> 3) << 6) << 9
    has = win[code]
    masks = (has.reshape(4096, 64).astype(np.uint64) << np.arange(64, dtype=np.uint64)).sum(axis=1, dtype=np.uint64)
    m = np.arange(512)
    pay = np.zeros((1 << 18, 512), dtype=np.int64)
    pay[has] = wt[code[has][:, None] | ((code[has] & 511)[:, None] ^ m) << 18]
    mid = lambda r: (code >> (1 + 3 * r) & 1) + (code >> (10 + 3 * r) & 1) - 1       # noqa: E731    excess of the middle cell of column r
    pay[has] += D * (mid(1) - mid(2))[has][:, None]          # the certificate counts the cell of the newest column, the Lean form that of the middle one: a change of the potentials only
    good = np.zeros((1 << 18, 512), dtype=bool)              # is the second window in the set
    good[has] = win[(code[has] >> 9)[:, None] | ((code[has] & 511)[:, None] ^ m) << 9]
    tie = np.zeros(1 << 18, dtype=np.int64)
    p = Z['pairs'].astype(np.int64)
    for g in MC.D4:
        tie[g[p & 511] | g[p >> 9] << 9] = Z['theta'].astype(np.int64) * scale
    tie = np.where(win, tie, 0)
    tie -= tie.min()
    tie = np.where(has, tie[code], 0)

    ties = 'psi' in Z.files
    local = E.get('ROWS') == '1' or many                             # the rows of the vertices go into the blocks (GolDensity/StripTiesRows.lean), not into tables that every block loads
    assert ties or not local, 'ROWS=1 is for certificates with the ties on four columns'
    for f in ('.lgt', '.lqt'):
        if os.path.exists(work + f):
            os.remove(work + f)
    if ties:                                                 # what a window pays when the next column letter d is read (mir and psi), and what the window a generation later gives back (psi)
        psi, mir = MC.four_columns(Z, scale)
        xw, yw, d = code & 511, code >> 9, np.arange(64)
        qt = np.where(has[:, None], psi[xw[:, None] | np.arange(8) << 9 | yw[:, None] << 12], 0)
        gt = np.where(has[:, None] & has[(w & 4095)[:, None] << 6 | d], mir[xw[:, None] | (d & 7) << 9 | (yw[:, None] | (d >> 3) << 9) << 12] + qt[:, d & 7], 0)
        ud = lambda v: (v >> 2 & 1) | (v & 2) | (v & 1) << 2 | (v >> 5 & 1) << 3 | (v & 16) | (v >> 3 & 1) << 5       # noqa: E731    a column letter upside down
        uw = ud(a) << 12 | ud(b) << 6 | ud(c)
        assert (qt[uw][:, ud(np.arange(8))] == qt).all() and (gt[uw][:, ud(d)] == gt).all(), 'the ties are not invariant under the flip'
        gt.astype(np.int64).tofile(work + '.lgt'), qt.astype(np.int64).tofile(work + '.lqt')
    np.concatenate([np.array([len(tab)], dtype=np.int32), tab.astype(np.int32).ravel()]).tofile(work + '.ltab')
    kind.astype(np.uint8).tofile(work + '.lkind'), inf.astype(np.int32).tofile(work + '.linf'), masks.tofile(work + '.lwm'), pay.tofile(work + '.lpay'), phi.tofile(work + '.lphi')
    def program(nm, *others):
        exe, src = os.path.join(ROOT, 'bin', nm), [os.path.join(ROOT, 'csrc', x + '.c') for x in (nm, *others)]
        if not os.path.exists(exe) or os.path.getmtime(exe) < max(map(os.path.getmtime, src)):
            subprocess.run(['gcc', '-O3', '-march=x86-64-v3', '-fopenmp', '-o', f'{exe}.{os.getpid()}', src[0]], check=True)
            os.replace(f'{exe}.{os.getpid()}', exe)
        return exe
    exe, start = program('marked_lean'), {}
    if E.get('START'):                                       # START=GRAPH,X: the potentials X.h (csrc/marked_bf.c) on the vertices of GRAPH as a start, in the new numbers; the middle cell is counted one column later here (pay above)
        g_, x_ = E['START'].split(',')
        k_, h_ = np.fromfile(g_ + '.key', dtype=np.uint64).astype(np.int64), np.fromfile(x_ + '.h', dtype=np.int64) * scale
        k_, q_ = (k_ >> 25) & 0x1FFFFFF, k_ & 0x1FFFFFF
        mid_ = ((inf >> 7) & 1) + ((inf >> 9) & 1) - 1       # of the middle column, from the upper state (inf is in the new order)
        k_, q_ = new[k_], new[q_]
        np.stack([k_ << 25 | q_, h_ - D * mid_[k_]], axis=1).tofile(work + '.start')
        del k_, q_, h_
        start = {'START': work + '.start'}
    r = subprocess.run([exe, work, E.get('LOG2CAP', '26'), E.get('MAXSW', '3000')], stdout=subprocess.PIPE, text=True, env={**E, 'START': '', **start, **({'ROWS': '1'} if many else {})})
    print(r.stdout, end='', flush=True)
    r.check_returncode()
    letters = int(r.stdout.split(' letters read')[0].split()[-1])
    if out == '-':                                           # only the question whether potentials exist
        return
    if many:
        exe = program('marked_blocks', 'marked_lean')
        subprocess.run([exe, work, 'order', E.get('LETTERS', '1e6')], check=True)
    v_ = work + ('.b' if many else '.v')
    key, h, first = np.memmap(v_ + 'key', dtype=np.uint64, mode='r'), np.memmap(v_ + 'h', dtype=np.int64, mode='r'), np.fromfile(v_ + 'fst', dtype=np.uint32).reshape(1 << 18, 64)
    nv = len(key)

    # the records
    ent = np.where(tab >= 0, tab, 0).astype(np.uint64) | (np.where(tab >= 0, phi, 0) + (1 << 39)).astype(np.uint64) << np.uint64(24)
    assert np.abs(phi).max() < 1 << 39 and len(tab) < 1 << 24
    ent = np.where(tab >= 0, ent, np.uint64(0))
    head = [(np.stack([flip], 1), 24), (np.stack([kind], 1), 8), (np.stack([inf], 1), 32)]
    ka = int(np.isin(kind, [2, 3, 4, 5]).sum())
    assert np.isin(kind[:ka], [2, 3, 4, 5]).all()
    short = ent[:ka, :NENT].copy()
    short[kind[:ka] == 3, 16] = ent[:ka][kind[:ka] == 3, 48]
    k2 = kind[:ka] == 2
    short[k2] = 0
    short[k2, 0], short[k2, 1] = ent[:ka][k2, 51], ent[:ka][k2, 60]
    SA = Records(name + 'SA', [(x[:ka], v) for x, v in head] + [(short, 64)])
    SB = Records(name + 'SB', [(x[ka:], v) for x, v in head] + [(ent[ka:], 64)])
    if local:
        V = Vertices(name + 'V', key, h, 10 if many else int(E.get('VCB', '8')))
    else:
        assert largest(h) < 1 << 47, 'potentials too large; SCALE=1 if the certificate has no open images'
        ab = np.stack([key >> np.uint64(25), key & np.uint64(0x1FFFFFF)], 1)
        deg, edge, sil = np.fromfile(work + '.vdeg', dtype=np.uint16), np.fromfile(work + '.vedge', dtype=np.uint64), np.fromfile(work + '.vsil', dtype=np.uint32).reshape(-1, 4)
        n = deg.astype(np.int64) + 4
        off, total, cb = in_chunks(n)
        assert total < 1 << 40
        V = Records(name + 'V', [(ab, 24), ((h + (1 << 47))[:, None], 48), (off[:, None], 40), (deg[:, None], 16)])
        e = np.zeros(total, dtype=np.uint64)
        for j in range(4):
            e[off + n - 4 + j] = sil[:, j].astype(np.uint64) << np.uint64(12)
        deg = n - 4
        e[np.repeat(off - np.concatenate([[0], np.cumsum(deg)[:-1]]), deg) + np.arange(len(edge))] = edge
        EE = Records(name + 'E', [(e[:, None], 40)], cb)
    assert first.max() < 1 << 28 and nv < 1 << (32 if local else 28)
    q = np.where(good, pay + eta + (1 << 47), 0)
    assert q.min() >= 0 and q.max() < 1 << 48 and tie.max() < 1 << 45
    B = Windows(name + 'B', has, q, first)
    TT = Records(name + 'T', [(tie[:, None], 48)])
    tabs = [SA, SB, V, B, TT] if local else [SA, SB, V, EE, B, TT]
    if ties:
        assert max(np.abs(gt).max(), np.abs(qt).max()) < 1 << 47
        GG = Records(name + 'G', [(np.where(has[:, None], gt + (1 << 47), 0), 48)])
        QQ = Records(name + 'Q', [(np.where(has[:, None], qt + (1 << 47), 0), 48)])
        tabs += [GG, QQ]
    say(f'{nv} vertices, {letters} letters read; records of {SA.W}, {SB.W}, {V.W}, 40, 26368 bits')

    lib_ = 'StripLoad' if many else 'StripTiesRows' if local else 'StripTiesFast' if ties else 'StripMarkedPack'
    rows_ = 'fun _ => 0' if local else f"fun n => Nat.shiftRight ({walk(EE, f'(Nat.shiftRight n {EE.cb})')}) (Nat.mul (Nat.mod n {1 << EE.cb}) 40)"
    mod, note = f'Strip{name}', f'(generated by `search/marked_lean_export.py`, do not edit)'
    sw = (DataShards if many else X3.ShardWriter)(out, mod)
    roots = [X3.emit_table(t, sw) for t in tabs]
    sw.close()
    allw = sum(int(v) << 64 * i for i, v in enumerate(masks))
    nxt = 0
    for i, v in enumerate(masks):
        o = 0
        for z in range(8):
            o |= int(v) >> 8 * z & 255
        nxt |= sum(255 << 8 * j for j in range(8) if o >> j & 1) << 64 * i
    second = f"\nnoncomputable def {name}X : TPack where\n  G := fun w => {GG.read('w')}\n  Q := fun w => {QQ.read('w')}\n" if ties else ''
    with open(f'{out}/{mod}.lean', 'w') as f:
        f.write(''.join(f'import GolDensity.{s}\n' for s in sw.names) + f'import GolDensity.{lib_}\n')
        f.write(f'\n/-!\n# Marked certificate `{name}` {note}\n\n{int(win.sum())} windows; {len(tab)} states, {nv} vertices, {letters} letters read, eta = {eta} / {D}.\n-/\n\nnamespace StripRegular\n\n' + SEQN.format(Records.seq) + ''.join(roots))
        f.write(f'''
noncomputable def {name} : MPack where
  K := {len(tab)}
  D := {D}
  eta := {eta}
  nv := {nv}
  S := fun k => bif Nat.blt k {ka} then {SA.read('k')} else {SB.read(f'(Nat.sub k {ka})')}
  V := fun i => {V.read('i')}
  E := {rows_}
  W := 0x{allw:x}
  X := 0x{nxt:x}
  B := fun w => {walk(B, 'w')}
  T := fun w => {TT.read('w')}

set_option maxHeartbeats 0 in
theorem {name}_start : {name}.num.startOK = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {name}_next : (List.range 64).all {name}.fNext = true := by decide +kernel
{second}
end StripRegular
''')
    per = int(E.get('PER', '8'))
    files, last = [], {}
    whole = [('A', 'fFull', 4096, 8)] if sector == 'all' else []      # nothing is assumed about the windows then
    vert = 'fVert'
    if ties:
        vert, whole = f'fVert4 {name}X', [('T', f'fTie {name}X', 4096, int(E.get('TBLOCK', '4')))] + whole
    term = lambda test: f'({name}.{test})' if ' ' in test else f'{name}.{test}'       # noqa: E731
    nmod = len(np.memmap(work + '.bmod', dtype=np.uint64, mode='r')) - 1 if many else 0
    for tag, test, total, size in (('S', 'fSt', len(tab), int(E.get('SBLOCK', '512'))), ('W', 'fPair', 4096, int(E.get('WBLOCK', '1'))), ('V', vert, nv, int(E.get('VBLOCK', '512'))), *whole):
        if tag == 'V' and many:                                  # written by csrc/marked_blocks.c
            files += [f'{mod}V{i}' for i in range(nmod)]
            last[tag] = nmod
            continue
        los = list(range(0, total, size))
        for i in range(0, len(los), per):
            m_ = f'{mod}{tag}{i // per}'
            files.append(m_)
            if tag == 'V' and local:                             # written by csrc/marked_lean.c
                continue
            with open(f'{out}/{m_}.lean', 'w') as f:
                f.write(f'import GolDensity.{mod}\n' + 'import GolDensity.StripMarkedAll\n' * (tag == 'A') + f'\n/-! Tests of `{name}` {note}. -/\n\nnamespace StripRegular\n\n' + 'set_option Elab.async false\n\n' * many)      # else every theorem waits in a thread of its own that keeps its memory
                for lo in los[i:i + per]:
                    f.write(f"set_option maxHeartbeats 0 in\ntheorem {name}_{tag}{lo} : allF {term(test)} {lo} {min(size, total - lo)} = true := by decide +kernel\n")
                lo, hi = los[i], min(total, los[i] + per * size)
                f.write(f'\ntheorem {name}_{tag}upTo{i // per} (h : TabCert2.UpTo {term(test)} {lo}) : TabCert2.UpTo {term(test)} {hi} :=\n  ' +
                        ''.join('upTo_allF (' for _ in los[i:i + per]) + 'h' + ''.join(f') {name}_{tag}{lo}' for lo in los[i:i + per]) + '\n\nend StripRegular\n')
        last[tag] = -(-len(los) // per)
    make = [os.path.abspath(work), 'blocks', name, '{dir}', '{i}', '{j}', E.get('BPER', '16')] if many else [os.path.abspath(work), 'rows', name, '{dir}', '{i}', '{j}', E.get('VBLOCK', '512'), str(per)]
    if local and E.get('VLATER') != '1':                     # VLATER=1: the jobs that check the blocks write them (the same command for a part of the numbers)
        subprocess.run([exe] + [x.format(dir=out, i=0, j=last['V']) for x in make], check=True)
    pack, tall = (f'_{"rows" if local else "ties"} {name} {name}X', f' {name}_Tall') if ties else (f' {name}', '')
    nxt_ = '' if many else f'\n    (fun a ha => List.all_eq_true.mp {name}_next a (List.mem_range.mpr ha))'
    of = (lambda x: f'{x}_of_blocks {name} {name}X') if many else (lambda x: f'{x}_of_pack{pack}')       # noqa: E731
    with open(f'{out}/{mod}Final.lean', 'w') as f:
        f.write(''.join(f'import GolDensity.{x}\n' for x in files) + f'\n/-! The tests of `{name}` together {note}. -/\n\nnamespace StripRegular\n\n')
        for tag, test, total, *_ in (('S', 'fSt', len(tab)), ('W', 'fPair', 4096), ('V', vert, nv), *whole):
            goal, none = (f'MPack.BUpTo {name} {name}X', 'MPack.bUpTo_zero') if tag == 'V' and many else (f'MPack.WUpTo {name} {name}X', 'MPack.wUpTo_zero') if tag == 'V' and local else (f'TabCert2.UpTo {term(test)}', 'fun _ h => absurd h (Nat.not_lt_zero _)')
            f.write(f'theorem {name}_{tag}all : {goal} {total} := by\n' + f'  have hx := MPack.next_ok fun a ha => List.all_eq_true.mp {name}_next a (List.mem_range.mpr ha)\n' * (tag == 'V' and many) + f'  have h0 : {goal} 0 := {none}\n')
            for i in range(last[tag]):
                f.write(f'  have h{i + 1} := {name}_{tag}upTo{i}{" hx " + name + "_Sall" if tag == "V" and many else ""} h{i}\n')
            f.write(f'  exact h{last[tag]}\n\n')
        f.write(f'''/-- **Every oscillator, of any period, whose windows `(x, life x)` in all generations lie in the set of `{name}`** ({int(win.sum())} windows)
has phase-averaged density eventually at most `1/2 + {eta}/(2·{D})`. -/
theorem {name}_density (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (hwin : ∀ t u, {name}.num.Win (W3 (life^[t] x) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (({eta} : ℕ) : ℝ) / ({D} : ℕ) / 2 + ε :=
  MPack.{of('density')} (by decide +kernel) (by decide +kernel) {name}_start {name}_Sall{nxt_} {name}_Vall {name}_Wall{tall} p hp x hx hwin
''')
        if sector == 'all':
            f.write(f'''
/-- **Every oscillator, of any period**, has phase-averaged density eventually at most `1/2 + {eta}/(2·{D})` = {0.5 + eta / D / 2:.12f}. -/
theorem oscillator_density_{name} (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (({eta} : ℕ) : ℝ) / ({D} : ℕ) / 2 + ε :=
  MPack.{of('oscillator_density')} (by decide +kernel) (by decide +kernel) {name}_start {name}_Sall{nxt_} {name}_Vall {name}_Wall{tall} {name}_Aall p hp x hx
''')
            if local:
                f.write(f'''
/-- **Every configuration, periodic or not**, has long-time average density at most `1/2 + {eta}/(2·{D})` = {0.5 + eta / D / 2:.12f}. -/
theorem longtime_density_{name} : LongTimeLe (1 / 2 + (({eta} : ℕ) : ℝ) / ({D} : ℕ) / 2) :=
  MPack.{of('longtime')} (by decide +kernel) (by decide +kernel) {name}_start {name}_Sall{nxt_} {name}_Vall {name}_Wall{tall} {name}_Aall
''')
        f.write('\nend StripRegular\n')
    lib = lambda m_: 'GolDensity.' + m_                       # noqa: E731    shards, pre, blocks, tops, axioms: what a lean-blocks unit reads
    json.dump(dict(shards=[lib(x) for x in sw.names], pre=['GolDensity.' + (lib_ if ties else 'StripMarkedAll'), lib(mod)], blocks=[lib(x) for x in files], tops=[lib(mod + 'Final')],
                   axioms=[f'StripRegular.{name}_density'] + [f'StripRegular.oscillator_density_{name}'] * (sector == 'all') + [f'StripRegular.longtime_density_{name}'] * (sector == 'all' and local), **({'make': dict(prefix=lib(mod + 'V'), command=['bin/' + os.path.basename(exe)] + make)} if local and E.get('VLATER') == '1' else {}), main=mod, final=mod + 'Final', vertices=nv, letters=letters, states=len(tab), windows=int(win.sum()), D=D, eta=eta), open(f'{out}/{mod}.manifest.json', 'w'), indent=1)
    say(f'{len(sw.names)} shards, {len(files)} block modules in {out}')


if __name__ == '__main__':
    main()
