"""Write GolDensity/Period2Forbid{k}{l}.lean, the forbidden-window stability theorem on a k x l pair
window, from the data of p2forbid_cert.py (CertP2F{k}{l}*; the 3 x 3 case is GolDensity/Period2Forbid.lean,
whose general lemmas this file reuses).
usage: python3 search/make_p2forbid_lean.py COLS ROWS KPEN "TORI"     (run from the repository root;
KPEN is the penalty coefficient printed by p2forbid_cert.py, TORI a description of the oscillators)"""
import os
import re
import sys

k, l, kpen, tori = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
tag = f"{k}{l}"
name, mod, flist, n = f"certP2F{tag}", f"CertP2F{tag}", f"p2forbidden{tag}", 2 * k * l
files = sorted((f for f in os.listdir("GolDensity/Certs") if re.fullmatch(mod + r"Bnb\d+\.lean", f)),
               key=lambda f: int(f[len(mod) + 3:-5]))
comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
imports = ["import GolDensity.Period2Forbid", f"import GolDensity.Certs.{mod}Data"] + \
          [f"import GolDensity.Certs.{f[:-5]}" for f in files]
src = "\n".join(imports) + f"""

/-!
# Period 2: the obstruction on the `{k} × {l}` pair window

The analogue of `GolDensity/Period2Forbid.lean` one size larger: on the `{k} × {l}` pair window
(value `88/171` for `4 × 3`), forbidding the mixed windows of the period-2 oscillators on the tori
{tori} brings the relaxation to exactly `1/2` (`search/p2_forbid.py`, exact rational certificate), so
every period-2 oscillator has density at most `1/2` plus `{kpen}` times the fraction of its
`{k} × {l}` pair windows that are forbidden (`search/p2forbid_cert.py`).
-/

open Finset

set_option maxRecDepth 100000

theorem {name}_static : {name}.checkStatic = true := by decide +kernel

{comb}
theorem {name}_sound : {name}.Sound := {name}.sound {name}_static {name}_bnb

theorem {name}_valid : {name}.base.validS {name}.s = true := by
  have h := {name}_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem {name}_kind :
    {name}.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

theorem {name}_xtree_wf : {name}_xtree.wf {n} = true := by decide +kernel

theorem {name}_xtree_paths : ∀ p ∈ {name}_xtree.nzPaths, p ∈ {flist} := by decide +kernel

theorem {name}_xtree_min : {name}_xtree.minLeaf = -({kpen} * {name}.base.den : ℤ) := by
  decide +kernel

/-- The `{k} × {l}` pair window of `x` at position `v` and time `t`, in the order of the window of
`{name}`. -/
def p2win{tag} (x : Config) (v : ℤ × ℤ) (t : ℕ) : List Bool :=
  {name}.base.W.map (fun q => lift x 2 (q + (v.1, v.2, (t : ℤ))))

theorem {name}_extraVal (b : ℕ → Bool) :
    {name}.extraVal b = {name}_xtree.eval ((List.range {n}).map b) := by
  simp [GCert.extraVal, {name}, Factor.val, List.range_succ]

theorem winPat_{name} (z : Pt → Bool) :
    (List.range {n}).map (winPat {name}.base.W z) = {name}.base.W.map z := by
  simp [winPat, {name}, {name}Base, List.range_succ]

/-- The fraction of forbidden `{k} × {l}` pair windows of `x` in `box v n`, over both phase orders. -/
noncomputable def p2forbFreq{tag} (x : Config) (v : ℤ × ℤ) (n : ℕ) : ℝ :=
  (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
    (if p2win{tag} x (v.1 + i, v.2 + j) t ∈ {flist} then (1 : ℝ) else 0)) / (2 * (n : ℝ) ^ 2)

/-- **Excess density of a period-2 oscillator needs the forbidden `{k} × {l}` windows.** -/
theorem period2_density_le_half_add_forbidden{tag} (x : Config) (hx : life^[2] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + {kpen} * p2forbFreq{tag} x v n + ε := by
  set M : ℝ := {kpen} * {name}.base.den
  let bad : Pt → ℝ := fun u =>
    if p2win{tag} x (u.1, u.2.1) (u.2.2 % 2).toNat ∈ {flist} then 1 else 0
  have hext : ∀ u : Pt, -(M * bad u) ≤
      ({name}.extraVal (winPat {name}.base.W (fun q => lift x 2 (q + u))) : ℝ) := by
    intro u
    obtain ⟨a, b, c⟩ := u
    rw [{name}_extraVal, winPat_{name}]
    have hw : {name}.base.W.map (fun q => lift x 2 (q + (a, b, c))) =
        p2win{tag} x (a, b) (c % 2).toNat := by
      unfold p2win{tag}
      exact List.map_congr_left fun q _ => lift_two_mod x q a b c
    rw [hw]
    simp only [bad]
    split_ifs with hf
    · have h1 := VTree.minLeaf_le_eval {name}_xtree (p2win{tag} x (a, b) (c % 2).toNat)
      rw [{name}_xtree_min] at h1
      have h2 : (-({kpen} * {name}.base.den : ℤ) : ℝ) ≤
          ({name}_xtree.eval (p2win{tag} x (a, b) (c % 2).toNat) : ℝ) := by exact_mod_cast h1
      simp only [M]; push_cast at h2 ⊢; linarith
    · have hlen : (p2win{tag} x (a, b) (c % 2).toNat).length = {n} := by
        simp [p2win{tag}, {name}, {name}Base]
      have h0 : {name}_xtree.eval (p2win{tag} x (a, b) (c % 2).toNat) = 0 := by
        by_contra hne
        exact hf ({name}_xtree_paths _ (VTree.mem_nzPaths _ {n} _ {name}_xtree_wf hlen hne))
      rw [h0]; simp
  have h := GCert.period2_density_le_add_bad {name} {name}_valid {name}_sound rfl {name}_kind
    x hx M bad hext
  have hc : ({name}.base.c : ℝ) / {name}.base.den = 1 / 2 := by
    norm_num [{name}, {name}Base]
  have hM : M / {name}.base.den = {kpen} := by
    simp only [M]; field_simp [show ({name}.base.den : ℝ) ≠ 0 by norm_num [{name}, {name}Base]]
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hB : (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n, bad (v.1 + i, v.2 + j, (t : ℤ))) =
      ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
        (if p2win{tag} x (v.1 + i, v.2 + j) t ∈ {flist} then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have ht2 : (((t : ℤ) % 2).toNat) = t := by
      have := Finset.mem_range.1 ht; omega
    simp only [bad, ht2]
  have := hN n hn v
  rw [hc, hM, hB] at this
  simpa [p2forbFreq{tag}] using this
"""
open(f"GolDensity/Period2Forbid{tag}.lean", "w").write(src)
print(f"wrote GolDensity/Period2Forbid{tag}.lean ({len(files)} prefix modules)")
