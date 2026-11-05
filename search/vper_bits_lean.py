"""Lean data and checks for the bitsliced vertical-period theorem (GolDensity/VPeriodBits.lean).

For vertical period p: the cyclic 3 x p words (valid edges of the column graph), the Bellman-Ford
potential h on column pairs (index X + 2^(2p) Y, X the left column; 0 off the graph), and its
threshold planes T_a = {pairs : h >= a}, a = 1 .. max h, which are nested by construction.  The
planes are written as chunks of CHUNK bits (Lean parses each literal separately) and assembled in
the kernel by `Bitslice.assemble`.  Modules:
  GolDensity/Certs/VBits<P>Data.lean      the planes, `vbits<P>T`
  GolDensity/Certs/VBits<P>Chk<k>.lean    one theorem `vchk P vbits<P>T M = true` per middle column
  GolDensity/VPeriod<P>Bits.lean          the combination and the density theorem
usage (from search/): [FILES=n] [CHUNK=bits] [BLOCK=b] [SUFFIX=s] [PERTURB=1] python3 vper_bits_lean.py P OUTDIR
  FILES: check modules (default 1); CHUNK: bits per literal (default 2^14); BLOCK: middle columns per
  combination theorem (default 64); SUFFIX: appended to the theorem names (e.g. _bits where a
  certificate proof of the same statement exists); PERTURB=1 lowers the potential on one tight edge
  (the kernel must then reject that column).  Build with search/vper_bits_build.sh P FILES JOBS.
Measured: p = 4, 256 columns, 31 s; p = 6, 4096 columns in 32 modules, ~3 CPU-s and up to 9 GB per
column module of 128 checks (loaded machine)."""
import os
import sys
import numpy as np
from p2_family_core import tables
from p2_thin_colgen import row_codes
from p2_vperiod import cyclic_words


def potential(p):
    C = 2 * p
    W3, ok, adm = tables()
    w = cyclic_words(adm[row_codes()], p)
    cols = [np.zeros(len(w), dtype=np.int64) for _ in range(3)]
    for r in range(p):
        for d in range(3):
            for t in range(2):
                cols[d] |= ((w[:, r] >> (d + 3 * t)) & 1) << (2 * r + t)
    L, M, R = cols
    live = np.array([bin(m).count('1') for m in range(1 << C)])
    kL, kR = L | (M << C), M | (R << C)
    uk, inv = np.unique(np.r_[kL, kR], return_inverse=True)
    src, dst, wt = inv[:len(w)], inv[len(w):], live[M] - p
    o = np.argsort(dst, kind='stable')
    src, dst, wt = src[o], dst[o], wt[o]
    st = np.flatnonzero(np.r_[True, dst[1:] != dst[:-1]])
    tg = dst[st]
    h = np.zeros(len(uk), dtype=np.int64)
    while True:
        best = np.maximum.reduceat(h[src] + wt, st)
        g = best > h[tg]
        if not g.any():
            break
        h[tg[g]] = best[g]
    H = np.zeros(1 << (2 * C), dtype=np.int64)
    H[uk] = h
    if os.environ.get('PERTURB'):
        tight = np.flatnonzero((live[M] - p + H[kL] - H[kR] == 0) & (H[kR] >= 1))
        e = tight[len(tight) // 2]
        H[kR[e]] -= 1
        print(f"  PERTURBED: h(M, R) - 1 at M = {M[e]}, R = {R[e]}", flush=True)
    else:
        assert (live[M] - p + H[kL] - H[kR] <= 0).all()
    print(f"p = {p}: {len(w)} valid edges, potential 0..{H.max()} on {len(uk)} pairs", flush=True)
    return H


def planes(H):
    """Threshold planes as Python ints: bit q of plane a-1 is H[q] >= a."""
    out = []
    for a in range(1, int(H.max()) + 1):
        bits = (H >= a).astype(np.uint8)
        out.append(int.from_bytes(np.packbits(bits, bitorder='little').tobytes(), 'little'))
    return out


def main():
    p, outdir = int(sys.argv[1]), sys.argv[2]
    nfiles = int(os.environ.get('FILES', '1'))
    chunk = int(os.environ.get('CHUNK', str(1 << 14)))
    C = 2 * p
    H = potential(p)
    T = planes(H)
    nb = 1 << (2 * C)
    assert nb % chunk == 0
    nch = nb // chunk
    name = f"vbits{p}"
    os.makedirs(os.path.join(outdir, 'Certs'), exist_ok=True)
    lines = ["import GolDensity.Bitslice", "",
             f"/-! Threshold planes of the column-pair potential for vertical period {p}",
             f"(`search/vper_bits_lean.py {p}`): plane `a` holds the pairs with potential ≥ a + 1. -/", ""]
    for a, t in enumerate(T):
        ch = [(t >> (chunk * k)) & ((1 << chunk) - 1) for k in range(nch)]
        lines.append(f"def {name}P{a} : List ℕ := [")
        lines.append(",\n".join(f"  {hex(c)}" for c in ch))
        lines.append("]")
        lines.append("")
    lines.append(f"/-- The {len(T)} threshold planes, assembled from chunks of {chunk} bits. -/")
    lines.append(f"def {name}T : List ℕ := [" + ", ".join(
        f"Bitslice.assemble {chunk} {name}P{a}" for a in range(len(T))) + "]")
    data = "\n".join(lines) + "\n"
    open(os.path.join(outdir, 'Certs', f"VBits{p}Data.lean"), 'w').write(data)
    ms = list(range(1 << C))
    for f in range(nfiles):
        part = ms[f::nfiles]
        body = [f"import GolDensity.Certs.VBits{p}Data", "",
                f"/-! Bitsliced checks for vertical period {p}, middle columns ≡ {f} mod {nfiles}. -/", "",
                "set_option maxRecDepth 100000", ""]
        for m in part:
            body.append(f"theorem {name}_chk{m} : Bitslice.vchk {p} {name}T {m} = true := by decide +kernel")
        open(os.path.join(outdir, 'Certs', f"VBits{p}Chk{f}.lean"), 'w').write("\n".join(body) + "\n")
    # the combination: blocks of BLOCK middle columns, then the blocks, as balanced trees
    block = int(os.environ.get('BLOCK', '64'))
    P = f"(P := fun M => Bitslice.vchk {p} {name}T M = true)"

    def tree(a, c, leaf):
        if c - a == 1:
            return leaf(a)
        b = (a + c) // 2
        return f"(VBits.range_join {P} {tree(a, b, leaf)} {tree(b, c, leaf)})"
    imps = [f"import GolDensity.Certs.VBits{p}Chk{f}" for f in range(nfiles)]
    fin = ["import GolDensity.VPeriodBits"] + imps + ["",
           f"/-!", f"# Period-2 oscillators with vertical period {p}, by bitsliced checks", "",
           f"`search/vper_bits_lean.py {p}`: the threshold planes of the Bellman–Ford potential of the column",
           f"graph (`GolDensity/Certs/VBits{p}Data.lean`), one kernel check per middle column",
           f"(`GolDensity/Certs/VBits{p}Chk*.lean`), and `VBits.vperiod_density_le_half`.", "-/", "",
           "set_option maxRecDepth 100000", "",
           f"theorem {name}_nested : Bitslice.nestedOK {name}T = true := by decide +kernel", ""]
    nblk = len(ms) // block
    for k in range(nblk):
        fin.append(f"theorem {name}_blk{k} : ∀ M, {k * block} ≤ M → M < {(k + 1) * block} → "
                   f"Bitslice.vchk {p} {name}T M = true :=")
        fin.append("  " + tree(k * block, (k + 1) * block,
                               lambda m: f"(VBits.range_one {m + 1} rfl {name}_chk{m})"))
        fin.append("")
    fin.append(f"theorem {name}_all : ∀ M < 2 ^ (2 * {p}), Bitslice.vchk {p} {name}T M = true :=")
    fin.append(f"  VBits.forall_lt_of_range " + tree(0, nblk, lambda k: f"{name}_blk{k}"))
    fin.append("")
    fin.append(f"/-- **Period-2 oscillators with vertical period {p} have density at most `1/2`** "
               f"(bitsliced proof). -/")
    fin.append(f"theorem period2_density_le_half_of_vperiod{p}{os.environ.get('SUFFIX', '')} : "
               f"DensBound2 (0, {p}) (1 / 2) := by")
    fin.append(f"  have h := VBits.vperiod_density_le_half (p := {p}) (by norm_num) {name}T {name}_nested "
               f"{name}_all")
    fin.append(f"  simpa using h")
    fin.append("")
    fin.append(f"/-- The same for horizontal period {p}. -/")
    fin.append(f"theorem period2_density_le_half_of_hperiod{p}{os.environ.get('SUFFIX', '')} : "
               f"DensBound2 ({p}, 0) (1 / 2) := by")
    fin.append(f"  simpa [swapXY] using period2_density_le_half_of_vperiod{p}{os.environ.get('SUFFIX', '')}.swapXY")
    open(os.path.join(outdir, f"VPeriod{p}Bits.lean"), 'w').write("\n".join(fin) + "\n")
    print(f"  wrote VBits{p}Data.lean ({len(data) / 1e6:.1f} MB, {len(T)} planes x {nch} chunks), "
          f"{nfiles} check modules and VPeriod{p}Bits.lean", flush=True)


if __name__ == '__main__':
    main()
