"""Scalable Lean check of a coupled thin certificate (ThinCoupled interface), height K.

Packed prefix tables (GolDensity/ThinCoupled/Packed.lean): a key's prefix (all rows but the last)
maps to a natural number packing the values of every possible last digit (41-bit slots, offset
2^40).  In the row enumeration the prefix lookups (L, R, T keys: rows 0..K-2 resp. 1..K-2; the B key
whole) do not involve the last row, so the kernel shares them between the words of one node.  The
window terms zq s - zq (rho s) are packed per pair of rows (a, b) over the third row c.
Writes, under GolDensity/ThinCoupled/<DIR>/ (namespace ThinCoupled.<NS>):
  HP{g}, VP{g}: prefix-table slices (key % G = g); ZP: window slots; Zt: zq; Tables: dispatch and the
  global hH, hV, zq; Chk{r0}: one declaration per (r0, r1), decide +kernel; and <NS>.lean: the
  assembly proving ThinCoupledOK K Proto6.allowed hH hV zq D cn D.
Checks every allowed word exactly in Python first (same formulas as the Lean leaf).
usage: [DIR=Proto8] [NS=Proto8] [G=61] python3 thin_cert_lean2.py K CERT.npz SOLUTION.npy   (from search/)"""
import os
import sys
import numpy as np
from p2_wide_thin import setup, words, square_orbit, pack
from p2_family_core import tables
from thin_cert_lean import code3, rows_of, rho, two, lean_int

OFF, W = 1 << 40, 41


def kn_tree(keys, vals):
    if len(keys) == 0:
        return ".nil"
    m = len(keys) // 2
    return f"(.node {int(keys[m])} {int(vals[m])}\n {kn_tree(keys[:m], vals[:m])}\n {kn_tree(keys[m + 1:], vals[m + 1:])})"


def kt_tree(keys, vals):
    if len(keys) == 0:
        return ".nil"
    m = len(keys) // 2
    return f"(.node {int(keys[m])} {lean_int(vals[m])}\n {kt_tree(keys[:m], vals[:m])}\n {kt_tree(keys[m + 1:], vals[m + 1:])})"


def knt_tree(idx, names):
    if len(idx) == 0:
        return ".nil"
    m = len(idx) // 2
    return f"(.node {idx[m]} {names[m]} {knt_tree(idx[:m], names[:m])} {knt_tree(idx[m + 1:], names[m + 1:])})"


def main():
    k, certf, sol = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    DIR = os.environ.get('DIR', f'Proto{k}'); NS = os.environ.get('NS', f'Proto{k}')
    G = int(os.environ.get('G', '61'))
    root = f'../GolDensity/ThinCoupled/{DIR}'
    os.makedirs(root, exist_ok=True)
    d = np.load(certf)
    D, cD = int(d['D']), int(d['cD'])
    assert D % 12 == 0
    Q = D // 12
    hk, gH, vk, hV = d['hkeys'], d['gH'], d['vkeys'], d['hV']
    gHd = dict(zip(hk.tolist(), gH.tolist())); hVd = dict(zip(vk.tolist(), hV.tolist()))
    # zq: rotation orbit values on code3 codes (units 1/D), as in thin_cert_export
    Qs = D // (12 if k % 2 == 0 else 6)
    ix = np.load(sol.replace('.npy', '_index.npz'))
    oH, oV, orbs = ix['oH'][:, 0], ix['oV'][:, 0], ix['orbs'][:, 0]
    xs = np.load(sol)
    Z = np.round(xs[1 + len(oH) + len(oV):] * Qs).astype(np.int64) * (D // Qs)
    _, ok, adm = tables()
    ok2 = ok.copy(); ok2[np.load('logs/p2_allowed_A2_extra.npy')] = True
    allowed = adm & ok2
    A = np.flatnonzero(allowed)
    zcodes = sorted(set(A.tolist()) | {rho(int(s)) for s in A})
    rp = np.array([rows_of(int(s)) for s in zcodes], dtype=np.int64)
    oc = square_orbit(rp, 3)[:, 0]
    pos = np.minimum(np.searchsorted(orbs, oc), len(orbs) - 1)
    zq = {s: (int(Z[p]) if orbs[p] == o else 0) for s, o, p in zip(zcodes, oc.tolist(), pos.tolist())}
    zr = {}
    for a in range(64):
        for b in range(64):
            for c in range(64):
                s = code3(a, b, c)
                if allowed[s]:
                    zr[(a, b, c)] = zq[s] - zq[rho(s)]
    masks = {}
    for (a, b, c) in zr:
        masks[a * 64 + b] = masks.get(a * 64 + b, 0) | (1 << c)
    # prefix tables
    hb, vb = 4 * (k - 1), 6 * (k - 2)                  # bits of the H prefix, V prefix
    HP, VP = {}, {}
    for q, v in gHd.items():
        p, dg = q & ((1 << hb) - 1), q >> hb
        HP[p] = HP.get(p, 0) | ((v + OFF) << (W * dg))
    for q, v in hVd.items():
        p, dg = q & ((1 << vb) - 1), q >> vb
        VP[p] = VP.get(p, 0) | ((v + OFF) << (W * dg))
    ZP = {}
    for (a, b, c), v in zr.items():
        ZP[a * 64 + b] = ZP.get(a * 64 + b, 0) | ((v + OFF) << (W * c))
    slot = lambda p, dg: ((p >> (W * dg)) % (1 << W)) - OFF
    tL = lambda r: two(r, 0); tR = lambda r: two(r, 1)
    pcf = lambda r: bin(r).count('1')
    # exact check of the Lean leaf on every allowed word
    T3 = setup(3, 'A2')
    x, N = words(T3, 3, k, reps_only=False)
    worst = -10 ** 30
    for wv in x.tolist():
        r = wv
        Lp = sum(tL(r[i]) << (4 * i) for i in range(k - 1)); Rp = sum(tR(r[i]) << (4 * i) for i in range(k - 1))
        Tp = sum(r[i + 1] << (6 * i) for i in range(k - 2)); Bp = sum(r[i] << (6 * i) for i in range(k - 2))
        mid = pcf(r[k // 2 - 1]) + pcf(r[k // 2]) if k % 2 == 0 else 2 * pcf(r[k // 2])
        delta = (slot(HP[Rp], tR(r[k - 1])) - slot(HP[Lp], tL(r[k - 1])) + slot(VP[Tp], r[k - 1])
                 - slot(VP[Bp], r[k - 2]) + sum(zr[(r[j], r[j + 1], r[j + 2])] for j in range(k - 2)))
        worst = max(worst, mid * Q + delta - cD)
    print(f"3x{k}: {N} words; leaf inequality max slack {worst} (must be <= 0); HP {len(HP)} prefixes, "
          f"VP {len(VP)} prefixes, ZP {len(ZP)} pairs", flush=True)
    assert worst <= 0
    hdr = f"import GolDensity.ThinCoupled.Packed\n\nset_option maxRecDepth 100000\n\nnamespace ThinCoupled.{NS}\n\n"
    for name, tab in (('HP', HP), ('VP', VP)):
        ks = np.array(sorted(tab), dtype=object)
        for g in range(G):
            sel = [p for p in ks if p % G == g]
            body = kn_tree(sel, [tab[p] for p in sel])
            open(f'{root}/{name}{g}.lean', 'w').write(hdr + f"/-- {name} slice {g}: {len(sel)} prefixes. -/\n"
                                                      f"noncomputable def {name}{g} : KN :=\n{body}\n\nend ThinCoupled.{NS}\n")
    zk = sorted(ZP)
    open(f'{root}/ZP.lean', 'w').write(hdr + f"noncomputable def ZP : KN :=\n{kn_tree(zk, [ZP[p] for p in zk])}\n\nend ThinCoupled.{NS}\n")
    zz = sorted(zq)
    open(f'{root}/Zt.lean', 'w').write(hdr.replace('Packed', 'KT') + f"noncomputable def Zt : KT :=\n{kt_tree(zz, [zq[s] for s in zz])}\n\nend ThinCoupled.{NS}\n")
    def kl_tree(keys, vals):
        if len(keys) == 0:
            return ".nil"
        m = len(keys) // 2
        return f"(.node {keys[m]} {vals[m]}\n {kl_tree(keys[:m], vals[:m])}\n {kl_tree(keys[m + 1:], vals[m + 1:])})"
    sk = sorted(masks)
    sv = ["[" + ", ".join(str(c) for c in range(64) if (masks[p] >> c) & 1) + "]" for p in sk]
    open(f'{root}/SL.lean', 'w').write(hdr + f"/-- successor lists of the row pairs. -/\nnoncomputable def SLt : KL :=\n{kl_tree(sk, sv)}\n\nend ThinCoupled.{NS}\n")
    mods = [f'HP{g}' for g in range(G)] + [f'VP{g}' for g in range(G)] + ['ZP', 'Zt', 'SL']
    imports = "\n".join(f"import GolDensity.ThinCoupled.{DIR}.{m}" for m in mods)
    open(f'{root}/Tables.lean', 'w').write(f"""import GolDensity.ThinCoupled.Proto6Density
{imports}

/-! Dispatch for the 3x{k} certificate in packed prefix tables (search/thin_cert_lean2.py). -/

set_option maxRecDepth 100000

namespace ThinCoupled.{NS}
open ThinCoupled

noncomputable def HPT : KNT := {knt_tree(list(range(G)), [f'HP{g}' for g in range(G)])}
noncomputable def VPT : KNT := {knt_tree(list(range(G)), [f'VP{g}' for g in range(G)])}

noncomputable def HPf (p : ℕ) : ℕ := (HPT.findT (p % {G})).find p
noncomputable def VPf (p : ℕ) : ℕ := (VPT.findT (p % {G})).find p
noncomputable def ZPf (a b : ℕ) : ℕ := ZP.find (a * 64 + b)

/-- The certificate's potentials as functions of the interface keys. -/
noncomputable def hH (q : ℕ) : ℤ := slotZ (HPf (q % 2 ^ {hb})) (q / 2 ^ {hb})
noncomputable def hV (q : ℕ) : ℤ := slotZ (VPf (q % 2 ^ {vb})) (q / 2 ^ {vb})
noncomputable def zq (q : ℕ) : ℤ := Zt.find q
noncomputable def zrS (a b c : ℕ) : ℤ := slotZ (ZPf a b) c

/-- Successor masks of the allowed set (those of the 3x6 prototype: the same A2 windows). -/
noncomputable def msk (a b : ℕ) : ℕ := Int.toNat (Proto6.Mt.find (a * 64 + b))

/-- The allowed third rows after the rows `a, b`. -/
noncomputable def succ (a b : ℕ) : List ℕ := SLt.find (a * 64 + b)

def D : ℕ := {D}
def Q : ℕ := {Q}
def cn : ℕ := {cD}

end ThinCoupled.{NS}
""")
    # chunk modules
    rsv = lambda r0, r1: [str(r0), str(r1)] + [f"r{i}" for i in range(2, k)]
    def horner(f, xs, base):
        e = f"{f}{xs[-1]}"
        for t in reversed(xs[:-1]):
            e = f"({f}{t} + {base} * {e})"
        return e
    def fast(rs):
        Lp = horner("tL ", rs[:-1], 16); Rp = horner("tR ", rs[:-1], 16)
        Tp = horner("", rs[1:-1], 64); Bp = horner("", rs[:-2], 64)
        mid = f"pcF {rs[k // 2 - 1]} + pcF {rs[k // 2]}" if k % 2 == 0 else f"2 * pcF {rs[k // 2]}"
        zs = " + ".join(f"zrS {rs[j]} {rs[j + 1]} {rs[j + 2]}" for j in range(k - 2))
        return (f"((({mid} : ℕ) : ℤ) * Q + (slotZ (HPf {Rp}) (tR {rs[-1]}) - slotZ (HPf {Lp}) (tL {rs[-1]}) +\n"
                f"      slotZ (VPf {Tp}) {rs[-1]} - slotZ (VPf {Bp}) {rs[-2]} + ({zs})) ≤ (cn : ℤ))")
    for r0 in range(64):
        out = [f"""import GolDensity.ThinCoupled.{DIR}.Tables

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.{NS}
open ThinCoupled
"""]
        for r1 in range(64):
            rs = rsv(r0, r1)
            b = f"decide {fast(rs)}"
            for i in range(k - 1, 1, -1):
                b = f"(succ {rs[i - 2]} {rs[i - 1]}).all fun r{i} =>\n      {b}"
            q = "\n    ".join(f"∀ r{i} ∈ succ {rs[i - 2]} {rs[i - 1]}," for i in range(2, k))
            out.append(f"""noncomputable def cB{r0}_{r1} : Bool :=
  {b}

theorem c{r0}_{r1} :
    {q}
    {fast(rs)} := by
  have h : cB{r0}_{r1} = true := by decide +kernel
  simp only [cB{r0}_{r1}, List.all_eq_true, decide_eq_true_eq] at h
  exact h
""")
        rs = [str(r0), "r1"] + [f"r{i}" for i in range(2, k)]
        q = "\n    ".join(["∀ r1, r1 < 64 →"] + [f"∀ r{i} ∈ succ {rs[i - 2]} {rs[i - 1]}," for i in range(2, k)])
        out.append(f"""theorem c{r0} :
    {q}
    {fast(rs)} := by
  intro r1 h1
  interval_cases r1
""" + "".join(f"  · exact c{r0}_{r1}\n" for r1 in range(64)) + f"\nend ThinCoupled.{NS}\n")
        open(f'{root}/Chk{r0}.lean', 'w').write("\n".join(out))
    print(f"wrote {len(mods)} data modules, Tables, 64 check modules under {root}", flush=True)


if __name__ == '__main__':
    main()
