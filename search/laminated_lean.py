"""Lean data and checks for laminated configurations (GolDensity/Laminated.lean; ROADMAP I1).

A period-2 configuration is laminated with period P = w + 2 when both generations agree with a
background slab on the rows P k and P k + 1.  Between two slabs lie w free rows (a strip).  Column
i of strip k (w cells x 2 generations, bit 2 r + t) together with the slab rows on both sides is an
extended column of w + 4 rows; three consecutive extended columns satisfy the Life constraints at
the rows 1 .. w + 2 (`Lam.edgeL`), i.e. at the strip rows and the slab rows next to them.  The slab
cell in row j of a column of parity e (e = column even) is beta(e, j) in both generations.

Potential: Bellman-Ford on the pairs (column i - 1, column i), separately for the two parities of
column i, with the weight live(middle) - b on every valid edge (all edges, not only those on
bi-infinite walks); b = w for density-1/2 slabs, w + 2 for dead slabs.  Threshold planes as in
vper_bits_lean.py, one list per parity.  Modules:
  GolDensity/Certs/Lam<W><B>Data.lean    the planes `lam<W><B>T0` (odd columns), `lam<W><B>T1` (even)
  GolDensity/Certs/Lam<W><B>Chk<k>.lean  `Lam.lchk w beta b e T_e T_(!e) M = true`, one per (e, M)
  GolDensity/Laminated<W><B>.lean        the combination and the density theorem
usage (from search/): [FILES=n] [CHUNK=bits] [BLOCK=b] python3 laminated_lean.py W BG OUTDIR
  BG: vstripes (beta = e), hstripes (beta = (j = 0)), dead (beta = false)."""
import os
import sys
import numpy as np
sys.path.insert(0, 'gadget')
from p2_family_core import tables
from p2_thin_colgen import row_codes

BETA = {'vstripes': lambda e, j: e, 'hstripes': lambda e, j: j == 0, 'dead': lambda e, j: False}
LEAN_BETA = {'vstripes': 'fun e _ => e', 'hstripes': 'fun _ j => decide (j = 0)', 'dead': 'fun _ _ => false'}
TAG = {'vstripes': 'V', 'hstripes': 'H', 'dead': 'D'}


def slab_row(beta, e_mid, j):
    """Row code (bits d + 3 t) of slab row j for the columns L, M, R (M of parity e_mid)."""
    par = [not e_mid, e_mid, not e_mid]
    return sum(int(beta(par[d], j)) << (d + 3 * t) for t in (0, 1) for d in range(3))


def edges(w, bg):
    import strip_wire as sw
    W3, ok, adm = tables()
    good = adm[row_codes()]
    beta = BETA[bg]
    out = []
    for e in (False, True):
        lo = (slab_row(beta, e, 0), slab_row(beta, e, 1))
        hi = lo
        B = sw.bands(good, w, lo, hi)
        L, M, R = sw.columns(B, w)
        out.append((e, L, M, R))
    return out


def potential(w, bg, b):
    C = 2 * w
    live = np.array([bin(m).count('1') for m in range(1 << C)])
    keys_s, keys_d, wts = [], [], []
    for e, L, M, R in edges(w, bg):
        # node key: parity of the right column of the pair (1 = even) * 2^(2C) + X + 2^C Y
        keys_s.append(int(e) * (1 << (2 * C)) + L + (M << C))
        keys_d.append(int(not e) * (1 << (2 * C)) + M + (R << C))
        wts.append(live[M] - b)
    ks, kd, wt = np.concatenate(keys_s), np.concatenate(keys_d), np.concatenate(wts)
    uk, inv = np.unique(np.r_[ks, kd], return_inverse=True)
    src, dst = inv[:len(ks)], inv[len(ks):]
    o = np.argsort(dst, kind='stable')
    src, dst, wt = src[o], dst[o], wt[o]
    st = np.flatnonzero(np.r_[True, dst[1:] != dst[:-1]])
    tg = dst[st]
    h = np.zeros(len(uk), dtype=np.int64)
    for it in range(10 * len(uk) + 10):
        best = np.maximum.reduceat(h[src] + wt, st)
        g = best > h[tg]
        if not g.any():
            break
        h[tg[g]] = best[g]
    else:
        raise SystemExit("positive cycle: no potential")
    H = np.zeros((2, 1 << (2 * C)), dtype=np.int64)
    H[uk >> (2 * C), uk & ((1 << (2 * C)) - 1)] = h
    hs, hd = H[ks >> (2 * C), ks & ((1 << (2 * C)) - 1)], H[kd >> (2 * C), kd & ((1 << (2 * C)) - 1)]
    assert (live[(ks & ((1 << (2 * C)) - 1)) >> C] - b + hs - hd <= 0).all()
    print(f"w = {w}, {bg} slabs, budget {b}: {len(ks)} valid edges, potential 0..{H.max()} "
          f"(odd {H[0].max()}, even {H[1].max()}) on {len(uk)} pairs", flush=True)
    return H


def planes(H):
    out = []
    for a in range(1, int(H.max()) + 1):
        bits = (H >= a).astype(np.uint8)
        out.append(int.from_bytes(np.packbits(bits, bitorder='little').tobytes(), 'little'))
    return out


def main():
    w, bg, outdir = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    nfiles = int(os.environ.get('FILES', '1'))
    C = 2 * w
    chunk = int(os.environ.get('CHUNK', str(min(1 << 14, 1 << (2 * C)))))
    b = w + 2 if bg == 'dead' else w
    H = potential(w, bg, b)
    name = f"lam{w}{TAG[bg]}"
    mod = f"Lam{w}{TAG[bg]}"
    nb = 1 << (2 * C)
    nch = nb // chunk
    os.makedirs(os.path.join(outdir, 'Certs'), exist_ok=True)
    split = os.environ.get('SPLIT', '0') == '1'      # one data module per parity (large w)
    head = ["import GolDensity.Bitslice", "",
            f"/-! Threshold planes of the column-pair potentials for laminated configurations, {w} free row{'s' if w > 1 else ''}",
            f"between {bg} slabs (`search/laminated_lean.py {w} {bg}`): `{name}T1` for pairs whose right column is",
            f"even, `{name}T0` for odd; plane `a` holds the pairs with potential ≥ a + 1. -/", ""]
    parts = {}
    for par in (0, 1):
        T = planes(H[par])
        lines = []
        for a, t in enumerate(T):
            ch = [(t >> (chunk * k)) & ((1 << chunk) - 1) for k in range(nch)]
            lines.append(f"def {name}P{par}_{a} : List ℕ := [")
            lines.append(",\n".join(f"  {hex(c)}" for c in ch))
            lines.append("]")
            lines.append("")
        lines.append(f"def {name}T{par} : List ℕ := [" + ", ".join(
            f"Bitslice.assemble {chunk} {name}P{par}_{a}" for a in range(len(T))) + "]")
        lines.append("")
        parts[par] = lines
    if split:
        size = 0
        for par in (0, 1):
            d = "\n".join(head + parts[par]) + "\n"
            size += len(d)
            open(os.path.join(outdir, 'Certs', f"{mod}Data{par}.lean"), 'w').write(d)
        data = "x" * size
        open(os.path.join(outdir, 'Certs', f"{mod}Data.lean"), 'w').write(
            f"import GolDensity.Certs.{mod}Data0\nimport GolDensity.Certs.{mod}Data1\n")
    else:
        data = "\n".join(head + parts[0] + parts[1]) + "\n"
        open(os.path.join(outdir, 'Certs', f"{mod}Data.lean"), 'w').write(data)
    beta = LEAN_BETA[bg]
    T = lambda e: f"{name}T{int(e)}"
    jobs = [(e, m) for e in (False, True) for m in range(1 << C)]
    ename = lambda e: 'true' if e else 'false'
    for f in range(nfiles):
        body = [f"import GolDensity.Laminated", f"import GolDensity.Certs.{mod}Data", "",
                f"/-! Bitsliced checks for laminated configurations ({w} free row{'s' if w > 1 else ''}, {bg} slabs), part {f} of {nfiles}. -/", "",
                "set_option maxRecDepth 100000", ""]
        for e, m in jobs[f::nfiles]:
            body.append(f"theorem {name}_chk{int(e)}_{m} : Lam.lchk {w} ({beta}) {b} {ename(e)} {T(e)} {T(not e)} {m} = true "
                        f":= by decide +kernel")
        open(os.path.join(outdir, 'Certs', f"{mod}Chk{f}.lean"), 'w').write("\n".join(body) + "\n")
    block = int(os.environ.get('BLOCK', '64'))
    imps = [f"import GolDensity.Certs.{mod}Chk{f}" for f in range(nfiles)]
    fin = ["import GolDensity.Laminated"] + imps + ["",
           "/-!", f"# Laminated configurations: {w} free row{'s' if w > 1 else ''} between {bg} slabs", "",
           f"`search/laminated_lean.py {w} {bg}`: the threshold planes of the Bellman–Ford potentials",
           f"(`GolDensity/Certs/{mod}Data.lean`), one kernel check per parity and middle column",
           f"(`GolDensity/Certs/{mod}Chk*.lean`), and `Lam.laminated_density_le_half`.", "-/", "",
           "set_option maxRecDepth 100000", ""]
    for par in (0, 1):
        fin.append(f"theorem {name}_nested{par} : Bitslice.nestedOK {name}T{par} = true := by decide +kernel")
    fin.append("")

    def tree(e, a, c, leaf):
        P = f"(P := fun M => Lam.lchk {w} ({beta}) {b} {ename(e)} {T(e)} {T(not e)} M = true)"
        if c - a == 1:
            return leaf(a)
        mid = (a + c) // 2
        return f"(VBits.range_join {P} {tree(e, a, mid, leaf)} {tree(e, mid, c, leaf)})"
    n = 1 << C
    blk = min(block, n)
    for e in (False, True):
        for k in range(n // blk):
            fin.append(f"theorem {name}_blk{int(e)}_{k} : ∀ M, {k * blk} ≤ M → M < {(k + 1) * blk} → "
                       f"Lam.lchk {w} ({beta}) {b} {ename(e)} {T(e)} {T(not e)} M = true :=")
            fin.append("  " + tree(e, k * blk, (k + 1) * blk,
                                   lambda m: f"(VBits.range_one {m + 1} rfl {name}_chk{int(e)}_{m})"))
            fin.append("")
        fin.append(f"theorem {name}_all{int(e)} : ∀ M < 2 ^ (2 * {w}), "
                   f"Lam.lchk {w} ({beta}) {b} {ename(e)} {T(e)} {T(not e)} M = true :=")
        fin.append(f"  VBits.forall_lt_of_range " + tree(e, 0, n // blk, lambda k: f"{name}_blk{int(e)}_{k}"))
        fin.append("")
    nm = {'vstripes': 'vstripes', 'hstripes': 'hstripes', 'dead': 'dead'}[bg]
    fin.append(f"/-- **Laminated configurations with {w} free row{'s' if w > 1 else ''} between {nm} slabs have density at most "
               f"`1/2`.** -/")
    fin.append(f"theorem laminated_{nm}_{w}_density_le_half : Lam.LamBound {w} ({beta}) (1 / 2) :=")
    fin.append(f"  Lam.laminated_density_le_half (b := {b}) {name}T1 {name}T0 {name}_nested1 {name}_nested0 "
               f"(by decide) {name}_all1 {name}_all0")
    open(os.path.join(outdir, f"Laminated{w}{TAG[bg]}.lean"), 'w').write("\n".join(fin) + "\n")
    print(f"  wrote {mod}Data.lean ({len(data) / 1e6:.2f} MB), {nfiles} check modules, Laminated{w}{TAG[bg]}.lean",
          flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == 'potential':
        for w in range(1, 7):
            for bg in ('vstripes', 'hstripes', 'dead'):
                potential(w, bg, w + 2 if bg == 'dead' else w)
    else:
        main()
