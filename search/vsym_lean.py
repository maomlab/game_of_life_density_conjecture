"""Lean data and checks for vertical period p by orbit checks (GolDensity/VPeriodSym.lean).

The least Bellman-Ford potential of the column graph (vper_tight.c, written to DIR/pi_<p>.bin as
int16 by key: left pair columns, 4 bits per row a0 b0 a1 b1) is invariant under the 28 symmetries
of the cylinder (row rotations and reflections, exchange of the generations).  Exported:
  * the 32 symmetries (a, f, ph) (28 + 4 repeated), inverse and multiplication tables;
  * the orbit representatives (least column of each orbit) and, for every column Y, (c, g) with
    Y = sigma_g(rep c);
  * for each representative, the threshold planes of its row h(., rep) as sorted lists of columns.
Modules:
  GolDensity/Certs/VSym<P>Data.lean     the data, `VSym<P>.d : VSym.SymData`
  GolDensity/Certs/VSym<P>Facts{A,T,S,N}.lean  the finite facts (decide +kernel)
  GolDensity/Certs/VSym<P>Orb<m>.lean   the orbit checks, `orb_<j>_<c>` for chunks of i
  GolDensity/VPeriod<P>Sym.lean         the combination and the density theorems
usage (from search/): [CHUNK=96] [JPER=9] python3 vsym_lean.py P PIFILE OUTDIR
Build with search/vsym_build.sh P JOBS."""
import os
import sys
import numpy as np


def main():
    p, pifile, outdir = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    chunk = int(os.environ.get('CHUNK', '96'))
    jper = int(os.environ.get('JPER', '9'))
    C = 2 * p
    N = 1 << C
    pi = np.fromfile(pifile, dtype=np.int16)
    assert len(pi) == 1 << (2 * C)
    k = np.arange(1 << (2 * C), dtype=np.int64)
    X = np.zeros_like(k)
    Y = np.zeros_like(k)
    for j in range(p):
        for t in (0, 1):
            X |= ((k >> (4 * j + 2 * t)) & 1) << (2 * j + t)
            Y |= ((k >> (4 * j + 2 * t + 1)) & 1) << (2 * j + t)
    H = np.zeros((N, N), dtype=np.int8)          # H[Y, X] = h(X, Y)
    H[Y, X] = pi
    del k, X, Y, pi
    K = int(H.max())

    def rmap(a, f, q):
        return (a + p - q) % p if f else (q + a) % p

    els = [(a, f, ph) for a in range(p) for f in (False, True) for ph in (False, True)]
    els = els + els[:32 - len(els)]
    perms = [[2 * rmap(a, f, kk // 2) + ((1 - kk % 2) if ph else kk % 2) for kk in range(C)]
             for (a, f, ph) in els]
    cols = np.arange(N)

    def csym(pm, Xs):
        out = np.zeros_like(Xs)
        for kk in range(C):
            out |= ((Xs >> pm[kk]) & 1) << kk
        return out
    imgs = np.stack([csym(pm, cols) for pm in perms])         # imgs[g, X] = sigma_g X
    ident = list(range(C))
    inv = [next(h for h in range(32) if [perms[g][perms[h][kk]] for kk in range(C)] == ident)
           for g in range(32)]
    mul = [[next(m for m in range(32) if [perms[j][perms[i][kk]] for kk in range(C)] == perms[m])
            for j in range(32)] for i in range(32)]
    for g in range(32):
        assert [perms[inv[g]][perms[g][kk]] for kk in range(C)] == ident
    canon = imgs.min(axis=0)
    reps = sorted(set(canon.tolist()))
    ridx = {r: i for i, r in enumerate(reps)}
    tab = [None] * N
    for i, r in enumerate(reps):
        for g in range(32):
            yv = int(imgs[g, r])
            if tab[yv] is None:
                tab[yv] = (i, g)
    assert all(t is not None for t in tab)
    # invariance of the potential (needed for the stabilizer facts and the orbit checks)
    for g in range(28):
        s = imgs[g]
        assert (H[np.ix_(s, s)] == H).all(), f"potential not invariant under {els[g]}"
    pos = [[sorted(np.flatnonzero(H[r] >= a).tolist()) for a in range(1, K + 1)] for r in reps]
    n = len(reps)
    print(f"p = {p}: {n} orbit representatives, potential 0..{K}, "
          f"{sum(len(l) for ls in pos for l in ls)} stored row bits", flush=True)

    os.makedirs(os.path.join(outdir, 'Certs'), exist_ok=True)
    ns = f"VSym{p}"
    lst = lambda xs: "[" + ", ".join(map(str, xs)) + "]"
    b = lambda v: "true" if v else "false"
    L = ["import GolDensity.VPeriodSymBase", "",
         f"/-! Data of the symmetric certificate for vertical period {p} (`search/vsym_lean.py {p}`). -/",
         "", "set_option maxRecDepth 100000", "", f"namespace {ns}", "",
         "def els : List (ℕ × Bool × Bool) := [" +
         ", ".join(f"({a}, {b(f)}, {b(ph)})" for a, f, ph in els) + "]",
         "def inv : List ℕ := " + lst(inv),
         "def mul : List (List ℕ) := [" + ", ".join(lst(r) for r in mul) + "]",
         "def cw : ℕ := 10"]
    assert n <= 1 << 10
    repN = sum(r << (C * i) for i, r in enumerate(reps))
    tabN = sum((c | (g << 10)) << (15 * yv) for yv, (c, g) in enumerate(tab))
    W = 1 << 14

    def chunks_of(v, name):
        nch = -(-v.bit_length() // W)
        L.append(f"def {name}C : List ℕ := [" + ", ".join(hex((v >> (W * q)) & ((1 << W) - 1)) for q in range(nch)) + "]")
        L.append(f"def {name} : ℕ := Bitslice.assemble {W} {name}C")
    chunks_of(repN, "repN")
    chunks_of(tabN, "tabN")
    for i in range(n):
        L.append(f"def pos{i} : List (List ℕ) := [" + ", ".join(lst(l) for l in pos[i]) + "]")
    L.append("def pos : List (List (List ℕ)) := [" + ", ".join(f"pos{i}" for i in range(n)) + "]")
    L.append(f"def d : VSym.SymData := {{ p := {p}, els := els, inv := inv, mul := mul, repN := repN, "
             f"cw := cw, tabN := tabN, pos := pos }}")
    L.append(f"end {ns}")
    open(os.path.join(outdir, 'Certs', f"{ns}Data.lean"), 'w').write("\n".join(L) + "\n")

    hdr = lambda part: [f"import GolDensity.Certs.{ns}Data", "",
                        f"/-! Finite facts of the symmetric certificate for vertical period {p} ({part}). -/", "",
                        "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "", f"namespace {ns}",
                        "open VSym Bitslice", ""]
    parts = {
        'A': ["theorem f_sym : (List.range 32).all (fun g => symOK d.p (d.el g).1 (d.el g).2.1) = true := by\n  decide +kernel",
              "theorem f_inv_lt : (List.range 32).all (fun g => decide (d.invOf g < 32)) = true := by\n  decide +kernel",
              "theorem f_inv_l : (List.range 32).all (fun g => (d.perm (d.invOf g)).map (fun s => (d.perm g).getD s 0) == List.range (2 * d.p)) = true := by\n  decide +kernel",
              "theorem f_inv_r : (List.range 32).all (fun g => (d.perm g).map (fun s => (d.perm (d.invOf g)).getD s 0) == List.range (2 * d.p)) = true := by\n  decide +kernel",
              "theorem f_mul_lt : (List.range 32).all (fun i => (List.range 32).all fun j => decide (d.mulOf i j < 32)) = true := by\n  decide +kernel",
              "theorem f_mul_eq : (List.range 32).all (fun i => (List.range 32).all fun j => (d.perm i).map (fun s => (d.perm j).getD s 0) == d.perm (d.mulOf i j)) = true := by\n  decide +kernel",
              f"theorem f_sorted : (List.range {n - 1}).all (fun i => decide (d.rep i < d.rep (i + 1))) = true := by\n  decide +kernel",
              f"theorem f_omin : (List.range {n}).all (fun i => (List.range 32).all fun g => decide (d.rep i ≤ d.sg g (d.rep i))) = true := by\n  decide +kernel"],
        'T': [f"theorem f_tab_{q} : (List.range' {q * 1024} 1024).all (fun Y => decide (d.cOf Y < {n}) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by\n  decide +kernel" for q in range(N // 1024)],
        'S': [f"theorem f_stab_{q} : (List.range' {a} {b - a}).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by\n  decide +kernel"
              for q, (a, b) in enumerate([(a, min(a + 48, n)) for a in range(0, n, 48)])],
        'N': [f"theorem f_pos : d.pos.all (fun ls => ls.all fun l => l.all fun P => decide (P < {N})) = true := by\n  decide +kernel",
              f"theorem f_nested : (List.range {n}).all (fun i => nestedOK (d.rows i)) = true := by\n  decide +kernel",
              f"theorem f_len : d.pos.all (fun ls => decide (ls.length ≤ {K})) = true := by\n  decide +kernel"],
    }
    for part, thms in parts.items():
        open(os.path.join(outdir, 'Certs', f"{ns}Facts{part}.lean"), 'w').write(
            "\n".join(hdr(part) + thms + ["", f"end {ns}"]) + "\n")

    chunks = [(a, min(a + chunk, n)) for a in range(0, n, chunk)]
    mods = []
    for m0 in range(0, n, jper):
        js = list(range(m0, min(m0 + jper, n)))
        O = [f"import GolDensity.Certs.{ns}Data", "import GolDensity.VPeriodSym", "",
             f"/-! Orbit checks for vertical period {p}: right representatives {js[0]}..{js[-1]}. -/", "",
             "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "", f"namespace {ns}", ""]
        for j in js:
            for c, (a, bb) in enumerate(chunks):
                O.append(f"theorem orb_{j}_{c} : ∀ i, {a} ≤ i → i < {bb} → d.orb i {j} = true :=\n"
                         f"  VSym.of_range' (f := fun i => d.orb i {j}) {a} {bb} (by decide +kernel)")
        O.append(f"end {ns}")
        mi = len(mods)
        open(os.path.join(outdir, 'Certs', f"{ns}Orb{mi}.lean"), 'w').write("\n".join(O) + "\n")
        mods.append(js)

    Fin = [f"import GolDensity.Certs.{ns}Facts{part}" for part in "ATSN"] + ["import GolDensity.VPeriodSym"] + [f"import GolDensity.Certs.{ns}Orb{mi}" for mi in range(len(mods))] + [
        "", "/-!", f"# Period-2 oscillators with vertical period {p}, by orbit checks", "",
        f"`search/vsym_lean.py {p}`: the potential of the column graph through {n} orbit representatives",
        f"under the 28 symmetries of the cylinder (`GolDensity/Certs/{ns}Data.lean`), the finite facts",
        f"(`{ns}Facts.lean`), {n}² orbit checks (`{ns}Orb*.lean`) and `VSym.SymData.density`.", "-/", "",
        "set_option maxRecDepth 100000", "", f"namespace {ns}", "open VSym", ""]

    def tree(lo, hi, leaf, Pp):
        if hi - lo == 1:
            return leaf(lo)
        mid = (lo + hi) // 2
        return f"(VBits.range_join {Pp} {tree(lo, mid, leaf, Pp)} {tree(mid, hi, leaf, Pp)})"
    for j in range(n):
        Pj = f"(P := fun i => d.orb i {j} = true)"
        Fin.append(f"theorem col_{j} : ∀ i < {n}, d.orb i {j} = true :=")
        Fin.append(f"  VBits.forall_lt_of_range {chunk_tree(chunks, j, Pj)}")
    Pc = f"(P := fun j => ∀ i < {n}, d.orb i j = true)"
    Fin.append(f"theorem orb_all : ∀ j < {n}, ∀ i < {n}, d.orb i j = true :=")
    Fin.append("  VBits.forall_lt_of_range " +
               tree(0, n, lambda j: f"(VBits.range_one {j + 1} rfl col_{j})", Pc))
    Pt = f"(P := fun Y => (decide (d.cOf Y < {n}) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true)"

    def ttree(lo, hi):
        if hi - lo == 1:
            return (f"(VSym.of_range' (f := fun Y => decide (d.cOf Y < {n}) && decide (d.gOf Y < 32) && "
                    f"(d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) {lo * 1024} {(lo + 1) * 1024} f_tab_{lo})")
        mid = (lo + hi) // 2
        return f"(VBits.range_join {Pt} {ttree(lo, mid)} {ttree(mid, hi)})"
    schunks = [(a, min(a + 48, n)) for a in range(0, n, 48)]
    Fs = "(fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P))"
    Ps = f"(P := fun i => {Fs} i = true)"

    def stree(lo, hi):
        if hi - lo == 1:
            a, b = schunks[lo]
            return f"(VSym.of_range' (f := {Fs}) {a} {b} f_stab_{lo})"
        mid = (lo + hi) // 2
        return f"(VBits.range_join {Ps} {stree(lo, mid)} {stree(mid, hi)})"
    Fin.append(f"theorem stab_all : ∀ i, 0 ≤ i → i < {n} → {Fs} i = true :=")
    Fin.append("  " + stree(0, len(schunks)))
    Fin.append(f"theorem tab_all : ∀ Y, 0 ≤ Y → Y < {N} → (decide (d.cOf Y < {n}) && decide (d.gOf Y < 32) && "
               f"(d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true :=")
    Fin.append("  " + ttree(0, N // 1024))
    Fin += ["",
            f"theorem facts : d.Facts {n} {K} where",
            "  hp := by decide",
            "  sym := of_all_range f_sym",
            "  inv_lt := fun g hg => of_decide_eq_true (of_all_range f_inv_lt g hg)",
            "  inv_l := fun g hg => beq_iff_eq.mp (of_all_range f_inv_l g hg)",
            "  inv_r := fun g hg => beq_iff_eq.mp (of_all_range f_inv_r g hg)",
            "  mul_lt := fun i hi j hj => of_decide_eq_true (of_all_range (of_all_range f_mul_lt i hi) j hj)",
            "  mul_eq := fun i hi j hj => beq_iff_eq.mp (of_all_range (of_all_range f_mul_eq i hi) j hj)",
            f"  sorted := lt_of_consec (r := d.rep) (n := {n}) (fun i hi => of_decide_eq_true (of_all_range f_sorted i (by omega)))",
            "  omin := fun i hi g hg => of_decide_eq_true (of_all_range (of_all_range f_omin i hi) g hg)",
            "  tab := by",
            "    intro Y hY",
            f"    have h := tab_all Y (Nat.zero_le _) (by simpa [d] using hY)",
            "    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h",
            "    exact ⟨h.1.1, h.1.2, h.2⟩",
            "  stab := by",
            "    intro i hi g hg hfix l hl P hP",
            "    have h := of_all_range (stab_all i (Nat.zero_le _) hi) g hg",
            "    simp only [hfix, beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h",
            "    exact h l hl P hP",
            "  pos_lt := by",
            "    intro i l hl P hP",
            "    have h := of_getD_all f_pos (by rfl) i",
            "    simp only [List.all_eq_true, decide_eq_true_eq] at h",
            "    simpa [d] using h l hl P hP",
            "  nested := of_all_range f_nested",
            "  len := fun i => of_decide_eq_true (of_getD_all f_len (by rfl) i)",
            "", f"end {ns}", "",
            f"/-- **Period-2 oscillators with vertical period {p} have density at most `1/2`** (orbit checks). -/",
            f"theorem period2_density_le_half_of_vperiod{p} : DensBound2 (0, {p}) (1 / 2) := by",
            f"  simpa [{ns}.d] using VSym.SymData.density {ns}.facts (fun i hi j hj => {ns}.orb_all j hj i hi)",
            "",
            f"/-- The same for horizontal period {p}. -/",
            f"theorem period2_density_le_half_of_hperiod{p} : DensBound2 ({p}, 0) (1 / 2) := by",
            f"  simpa [swapXY] using period2_density_le_half_of_vperiod{p}.swapXY"]
    open(os.path.join(outdir, f"VPeriod{p}Sym.lean"), 'w').write("\n".join(Fin) + "\n")
    print(f"  wrote {ns}Data.lean ({sum(len(x) for x in L) / 1e6:.2f} MB), {ns}Facts.lean, "
          f"{len(mods)} orbit modules ({len(chunks)} chunks of {chunk} per representative), VPeriod{p}Sym.lean",
          flush=True)


def chunk_tree(chunks, j, Pj):
    def go(lo, hi):
        if hi - lo == 1:
            return f"orb_{j}_{lo}"
        mid = (lo + hi) // 2
        return f"(VBits.range_join {Pj} {go(lo, mid)} {go(mid, hi)})"
    return go(0, len(chunks))


if __name__ == '__main__':
    main()
