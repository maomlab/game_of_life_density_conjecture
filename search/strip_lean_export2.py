"""Export an exact strip certificate as a Lean data module for StripRegular.TabCert2 ((L3), 2026-12-05).

The certificate (integer phi over a common denominator D, from search/strip_g3_exact.py) on the 69
window classes with the extension skeleton of the given depth (up x down) is put in the form of
StripRegular.Edges (strips.lean_form at the target eta, checked by strips.check_lean_form); the
product vertices after the first two letters are numbered in increasing order of their key
StripRegular.vkey, and every vertex lists its successors by number.  All tables are chunked
(GolDensity/NatTable.lean): chunks of 2^CB fields at the leaves of a balanced tree.
usage: python3 search/strip_lean_export2.py NAME CERT.npz DEPTH ETA OUTDIR/ [BLOCK] [PER_FILE]   (ETA a fraction)
writes OUTDIR/StripNAME.lean (data, start checks), StripNAMEBlk*.lean (vertex blocks), StripNAMEEdges.lean"""
import os
import sys
import time
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from gol_density import strips as S  # noqa: E402

CB = 10                       # 1024 fields per chunk


def vkey(f, a, b, k, kk):
    return ((((1 if f else 0) * 64 + a) * 64 + b) * 2 ** 24 + k) * 2 ** 24 + kk


class Table:
    """Fixed-width fields (unsigned, or signed with offset 2^(W-1)) in chunks at the leaves of a tree."""

    def __init__(self, name, values, signed=False, W=None, cb=CB):
        self.name, self.signed, self.cb = name, signed, cb
        vals = [int(v) for v in values]
        if W is None:
            m = max((abs(v) for v in vals), default=0)
            W = max(1, m.bit_length() + (2 if signed else 0))
        self.W = W
        off = 1 << (W - 1) if signed else 0
        n = 1 << cb
        nch = max(1, -(-len(vals) // n))
        self.bits = max(0, (nch - 1).bit_length())      # depth of the tree
        nch = 1 << self.bits
        self.chunks = []
        for c in range(nch):
            x = 0
            for i, v in enumerate(vals[c * n:(c + 1) * n]):
                u = v + off
                assert 0 <= u < (1 << W), (name, v, W)
                x |= u << (i * W)
            self.chunks.append(x)

    def lean_defs(self):
        out = [f'def {self.name}_{c} : ℕ := 0x{x:x}' for c, x in enumerate(self.chunks)]

        # Trees of more than 2048 leaves are split into named subtrees of 1024 leaves (same shape):
        # one 4096-leaf term exceeded the recursion depth of the code generator (union H, 2026-12-09).
        sub = 1024 if len(self.chunks) > 2048 else 0

        def tree(lo, hi):
            if hi - lo == 1:
                return f'.leaf {self.name}_{lo}'
            if sub and tree.top and hi - lo == sub:            # (len(chunks) is a power of 2)
                return f'{self.name}_s{lo // sub}'
            mid = (lo + hi) // 2
            return f'.node ({tree(lo, mid)}) ({tree(mid, hi)})'
        if sub:
            tree.top = False
            for k in range(len(self.chunks) // sub):
                out.append(f'def {self.name}_s{k} : NTree := {tree(k * sub, (k + 1) * sub)}')
        tree.top = True
        out.append(f'def {self.name} : NTree := {tree(0, len(self.chunks))}')
        return '\n'.join(out)

    def get(self, idx):
        f = 'getZ' if self.signed else 'get'
        return f'({self.name}.{f} {max(self.bits - 1, 0)} {self.cb} {self.W} ({idx}))'


def main(name, cert_path, depth, eta, out, block=1024, per_file=8):
    t0 = time.time()
    z = np.load(cert_path)
    phiD, D = z['phiD'], int(z['D'])
    W_ = S.window_set('classes:' + os.environ.get('STRIP_CLASSES', os.path.join(os.path.dirname(__file__), '..', 'hpc/units/data/support_A2D_3x10.json')))
    sk = S.with_words_env(S.product_skeleton(S.extension_skeleton(W_, depth, 'up'), S.extension_skeleton(W_, depth, 'down')))
    tab = S.skeleton_table(sk)
    K = sk.K
    assert K == phiD.shape[0] and K < 2 ** 24
    cert = S.StripCert(0.0, 0.0, phiD.astype(np.float64) / D, np.zeros(K), None, None, None, 'exact')
    F = S.lean_form(W_, sk, cert, denom=D, eta_override=eta, max_sweeps=200000)
    assert all(F['phi'][(k, g)] == int(phiD[k, g]) for k in range(K) for g in range(16))
    assert S.check_lean_form(W_, sk, F)
    print(f'Lean form: eta {F["eta"]}/{D}, C {F["C"]}/{D}, |h1| {len(F["h1"])}, |h2| {len(F["h2"])} '
          f'({time.time() - t0:.0f}s)', flush=True)
    top, bot = S.top, S.bot
    trip = {}
    for code in map(int, W_):
        l, m, r = S.window_letters(code)
        trip.setdefault((l, m), set()).add(r)
    keys = sorted(F['h2'], key=lambda v: vkey(*v))
    num = {v: i for i, v in enumerate(keys)}
    nv = len(keys)

    def nxt(k, g):
        n = int(tab[k, g])
        return None if n < 0 else n
    off, E = [0], []
    for (f, a, b, k, kk) in keys:
        for d in range(64):
            if d not in trip.get((a, b), ()):
                continue
            k2, kk2 = nxt(k, top(d)), nxt(kk, bot(d))
            if k2 is None or kk2 is None:
                continue
            E.append(d + 64 * num[(True, b, d, k2, kk2)])
        off.append(len(E))
    R1 = sorted(F['h1'])
    firsts = []
    for (d0, k, kk) in R1:
        lst = []
        for d1 in range(64):
            if not any(r in trip.get((d0, d1), ()) for r in range(64)):
                continue
            k2, kk2 = nxt(k, top(d1)), nxt(kk, bot(d1))
            if k2 is None or kk2 is None:
                continue
            lst.append((d1, num[(False, d0, d1, k2, kk2)]))
        firsts.append(lst)
    vl = [sorted(trip.get((a, b), ())) for a in range(64) for b in range(64)]
    voff, ve = [0], []
    for lst in vl:
        ve.extend(lst)
        voff.append(len(ve))
    p = name
    T_voff = Table(f'{p}VOff', voff)
    T_ve = Table(f'{p}VE', ve)
    T_step = Table(f'{p}Step', [int(tab[k, g]) + 1 for k in range(K) for g in range(16)])
    T_phi = Table(f'{p}Phi', [int(phiD[k, g]) for k in range(K) for g in range(16)], signed=True)
    T_key = Table(f'{p}Key', [vkey(*v) for v in keys], W=61)
    T_hv = Table(f'{p}Hv', [F['h2'][v] for v in keys], signed=True)
    T_off = Table(f'{p}Off', off)
    T_e = Table(f'{p}E', E)
    h1vals = [F['h1'][v] for v in R1]
    tables = [T_voff, T_ve, T_step, T_phi, T_key, T_hv, T_off, T_e]
    print(f'nv {nv}, edges {len(E)}, tables {sum(len(t.chunks) for t in tables)} chunks, '
          f'widths phi {T_phi.W} hv {T_hv.W} ({time.time() - t0:.0f}s)', flush=True)
    first_lit = ',\n    '.join('[' + ', '.join(f'({d}, {j})' for d, j in lst) + ']' for lst in firsts)
    h1_lit = ', '.join(str(v) for v in h1vals)
    R1_lit = ', '.join(f'({d0}, {k}, {kk})' for (d0, k, kk) in R1)
    mod = f'Strip{p}'
    head = f'''/-!
# Exported strip certificate `{p}` ((L3); generated by `search/strip_lean_export2.py`, do not edit)

The 69 window classes of the 3×10 optimum, extension skeleton of depth {depth} (up × down, {K} states),
exact potentials over `D = {D}`: slack η = {F["eta"]}/{D} = {Fraction(F["eta"], D)}, level C = {F["C"]}/{D}.
{nv} numbered product vertices, {len(E)} edges.
'''
    src = f'''import GolDensity.StripCheck2
import GolDensity.NatTable

{head}This module holds the data and the start checks; the vertex checks are in blocks
(`{mod}Blk*`), combined in `{mod}Edges`.
-/

namespace StripRegular

{chr(10).join(t.lean_defs() for t in tables)}

def {p}First : List (List (ℕ × ℕ)) := [
    {first_lit}]

def {p}H1 : List ℤ := [{h1_lit}]

def {p}R1 : List (ℕ × ℕ × ℕ) := [{R1_lit}]

def {p}T : TabCert2 where
  D := {D}
  step := fun k g => match {T_step.get('k * 16 + g')} with | 0 => none | n + 1 => some n
  phi := fun k g => {T_phi.get('k * 16 + g')}
  psi := fun _ => 0
  eta := {F["eta"]}
  C := {F["C"]}
  vlist := fun a b =>
    let o := {T_voff.get('a * 64 + b')}
    (List.range ({T_voff.get('a * 64 + b + 1')} - o)).map fun t => {T_ve.get('o + t')}
  h1 := fun d0 _ _ => ({p}H1.zip {p}R1).foldr (fun e acc => if e.2.1 = d0 then e.1 else acc) 0
  R1 := {p}R1
  nv := {nv}
  key := fun i => {T_key.get('i')}
  hv := fun i => {T_hv.get('i')}
  succ := fun i =>
    let o := {T_off.get('i')}
    (List.range ({T_off.get('i + 1')} - o)).map fun t =>
      let e := {T_e.get('o + t')}
      (e % 64, e / 64)
  first := fun n => {p}First.getD n []

set_option maxHeartbeats 0 in
theorem {p}_start : {p}T.checkStart = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem {p}_first : {p}T.checkFirst = true := by decide +kernel

end StripRegular
'''
    outdir = os.path.dirname(out) or '.'
    open(os.path.join(outdir, f'{mod}.lean'), 'w').write(src)
    nb = -(-nv // block)
    files = -(-nb // per_file)
    for fi in range(files):
        thms = []
        for b in range(fi * per_file, min(nb, (fi + 1) * per_file)):
            thms.append(f'''set_option maxHeartbeats 0 in
theorem {p}_blk{b} : (List.range' {b * block} {min(block, nv - b * block)}).all {p}T.vertOK = true := by decide +kernel''')
        open(os.path.join(outdir, f'{mod}Blk{fi}.lean'), 'w').write(f'''import GolDensity.{mod}

{head}Vertex checks, blocks {fi * per_file} to {min(nb, (fi + 1) * per_file) - 1} of {block} vertices.
-/

namespace StripRegular

{chr(10).join(thms)}

end StripRegular
''')
    chain = ['  have h0 : TabCert2.UpTo {p}T.vertOK 0 := TabCert2.upTo_zero _'.replace('{p}', p)]
    for b in range(nb):
        hi = min(nv, (b + 1) * block)
        chain.append(f'  have h{hi} : TabCert2.UpTo {p}T.vertOK {hi} := '
                     f'TabCert2.upTo_block h{b * block} {p}_blk{b}')
    imports = chr(10).join(f'import GolDensity.{mod}Blk{fi}' for fi in range(files))
    open(os.path.join(outdir, f'{mod}Edges.lean'), 'w').write(f'''{imports}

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
    print(f'{mod}: {len(src) / 1e6:.1f} MB data, {nb} blocks in {files} files ({time.time() - t0:.0f}s)', flush=True)


if __name__ == '__main__':
    a = sys.argv[1:]
    main(a[0], a[1], int(a[2]), Fraction(a[3]), a[4], *(int(x) for x in a[5:7]))
