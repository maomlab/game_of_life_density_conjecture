"""Write GolDensity/DiagonalSpeed.lean: the maximal density of oscillators that move diagonally at
the speed of light (life x is x moved by (±1, ±1)) is exactly 1/3.
Upper bounds: the 4 x 4 space-time certificates certST{tag}x1w44 (st_export.py a b 1 4 4 ... 1/3).
Lower bounds: a still life of density 1/3 on the 6 x 6 torus (SAT, logs/diag_speed_tiles.json),
two of every six diagonals live, invariant under (1, 1), and its reflections.
usage: python3 search/make_diag_speed_lean.py   (run from the repository root)"""
import json
import os
import re

data = json.load(open("search/logs/diag_speed_tiles.json"))
imports = ["import GolDensity.SpaceTimeSharp"]
body = []
for tag, d in data.items():
    mod, name = f"CertST{tag}x1w44", f"certST{tag}x1w44"
    files = sorted(f for f in os.listdir("GolDensity/Certs") if re.fullmatch(mod + r"Bnb\d+\.lean", f))
    imports += [f"import GolDensity.Certs.{mod}Data"] + [f"import GolDensity.Certs.{f[:-5]}" for f in files]
    comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
    a, b = d["s"]
    t = d["tiles"]
    tl = ", ".join(map(str, t + [t[0]]))
    body.append(f"""
/-! ### `({a}, {b})` -/

theorem {name}_static : {name}.checkStatic = true := by decide +kernel

{comb}
theorem {name}_sound : {name}.Sound := {name}.sound {name}_static {name}_bnb

theorem {name}_valid : {name}.base.validT {name}.S = true := by
  have h := {name}_static
  simp only [SCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem {name}_life : {name}.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

theorem stBound_{tag} : STBound ({a}, {b}) 1 (1 / 3) := by
  intro p hp x hx hsx
  have h := SCert.oscillator_density_le {name} {name}_valid {name}_sound {name}_life
    p hp x hx ({a}, {b}) 1 rfl hsx
  have hc : ({name}.base.c : ℝ) / {name}.base.den = 1 / 3 := by
    norm_num [{name}, {name}Base]
  simpa only [hc] using h

def dsTiles_{tag} : List ℕ := [{tl}]

def dsX_{tag} (k : ℕ) : Config := perConfig 6 6 (dsTiles_{tag}.getD k 0)

set_option maxHeartbeats 0 in
theorem ds_steps_{tag} : ∀ k ∈ range 6, ∀ a ∈ range 6, ∀ c ∈ range 6,
    life (dsX_{tag} k) ((a : ℤ), (c : ℤ)) = dsX_{tag} (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem life_dsX_{tag} (k : ℕ) (hk : k < 6) : life (dsX_{tag} k) = dsX_{tag} (k + 1) :=
  life_perConfig_eq 6 6 _ _ (by norm_num) (by norm_num) (ds_steps_{tag} k (Finset.mem_range.mpr hk))

theorem iterate_dsX_{tag} : ∀ k ≤ 6, life^[k] (dsX_{tag} 0) = dsX_{tag} k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_dsX_{tag} k (by omega)]

theorem dsX_period_{tag} : life^[6] (dsX_{tag} 0) = dsX_{tag} 0 := by
  rw [iterate_dsX_{tag} 6 le_rfl]; rfl

set_option maxHeartbeats 0 in
theorem dsX_move_{tag} : ∀ w, (life^[1] (dsX_{tag} 0)) (w + ({a}, {b})) = dsX_{tag} 0 w := by
  rw [iterate_dsX_{tag} 1 (by norm_num)]
  exact perConfig_shift2 6 6 _ _ (by norm_num) (by norm_num) _ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem liveCount_dsX_{tag} (k : ℕ) (hk : k < 6) (n : ℕ) :
    (liveCount (dsX_{tag} k) (box (0, 0) (6 * n)) : ℝ) = 12 * n ^ 2 := by
  have h : ∀ k < 6, ∑ i ∈ range 6, ∑ j ∈ range 6,
      (if dsX_{tag} k ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = 12 := by
    decide +kernel
  have := liveCount_perConfig 6 6 (dsTiles_{tag}.getD k 0) 6 _ dvd_rfl dvd_rfl (h k hk) n
  rw [dsX_{tag}, this]
  push_cast; ring

theorem density_dsX_{tag} (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgDensity (dsX_{tag} 0) 6 (0, 0) (6 * n) = 1 / 3 := by
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [iterate_dsX_{tag} 0 (by norm_num), iterate_dsX_{tag} 1 (by norm_num),
    iterate_dsX_{tag} 2 (by norm_num), iterate_dsX_{tag} 3 (by norm_num),
    iterate_dsX_{tag} 4 (by norm_num), iterate_dsX_{tag} 5 (by norm_num),
    liveCount_dsX_{tag} 0 (by norm_num), liveCount_dsX_{tag} 1 (by norm_num),
    liveCount_dsX_{tag} 2 (by norm_num), liveCount_dsX_{tag} 3 (by norm_num),
    liveCount_dsX_{tag} 4 (by norm_num), liveCount_dsX_{tag} 5 (by norm_num)]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
  ring

theorem not_stBound_{tag} (c : ℝ) (hc : c < 1 / 3) : ¬ STBound ({a}, {b}) 1 c := by
  intro h
  obtain ⟨N, hN⟩ := h 6 (by norm_num) (dsX_{tag} 0) dsX_period_{tag} dsX_move_{tag}
    ((1 / 3 - c) / 2) (by linarith)
  have h1 := hN (6 * (N + 1)) (by omega) (0, 0)
  rw [density_dsX_{tag} (N + 1) (by omega)] at h1
  linarith
""")

hdr = """
/-!
# Diagonal motion at the speed of light: the maximal density is exactly `1/3`

An oscillator `x` with `life x` equal to `x` moved by `(±1, ±1)` moves diagonally by one cell per
generation, the speed of light.  The space-time certificates on a `4 × 4` window
(`search/st_export.py a b 1 4 4 ... 1/3`) give density at most `1/3`.  The bound is attained by a
still life found by SAT on the `6 × 6` torus: two of every six diagonals are live
(`i - j ≡ 1, 3 mod 6`).  It is invariant under `(1, 1)`, so `life x = x` is `x` moved by `(1, 1)`:
the densest diagonal light-speed patterns need not move at all.  (The proofs below treat it as an
oscillator of period `6`, which it is trivially.)  Together with `st_period_density_sup` this settles the maximal density for
every vector `(a, b, 1)`, `|a|, |b| ≤ 1`: `1/2`, except `1/3` for the diagonal ones.
-/

open Finset

set_option maxRecDepth 100000

/-- Translation of a doubly periodic configuration onto another one, from one tile. -/
theorem perConfig_shift2 (m₁ m₂ s t : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (d : ℤ × ℤ)
    (h : ∀ a ∈ range m₁, ∀ c ∈ range m₂,
      perConfig m₁ m₂ s ((a : ℤ) + d.1, (c : ℤ) + d.2) = perConfig m₁ m₂ t ((a : ℤ), (c : ℤ))) :
    ∀ w, perConfig m₁ m₂ s (w + d) = perConfig m₁ m₂ t w := by
  intro w
  have h1 : perConfig m₁ m₂ s (w + d) =
      perConfig m₁ m₂ s ((w.1 % m₁) + d.1, (w.2 % m₂) + d.2) := by
    rw [perConfig_add]; rfl
  have h2 := perConfig_mod m₁ m₂ t w
  have e₁ : 0 ≤ w.1 % (m₁ : ℤ) := Int.emod_nonneg _ (by omega)
  have e₂ : 0 ≤ w.2 % (m₂ : ℤ) := Int.emod_nonneg _ (by omega)
  have l₁ : w.1 % (m₁ : ℤ) < m₁ := Int.emod_lt_of_pos _ (by omega)
  have l₂ : w.2 % (m₂ : ℤ) < m₂ := Int.emod_lt_of_pos _ (by omega)
  have := h (w.1 % (m₁ : ℤ)).toNat (by simp; omega) (w.2 % (m₂ : ℤ)).toNat (by simp; omega)
  rw [Int.toNat_of_nonneg e₁, Int.toNat_of_nonneg e₂] at this
  rw [h1, h2, this]
"""

final = """
/-- **Diagonal motion at the speed of light.**  If `life x` is `x` moved by `(a, b)` with
`a, b ∈ {±1}`, the density of `x` is at most `1/3`, and `1/3` is attained. -/
theorem diagonal_light_speed_density_sup (a b : ℤ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    STBound (a, b) 1 (1 / 3) ∧ ∀ c : ℝ, c < 1 / 3 → ¬ STBound (a, b) 1 c := by
  have ha' : a = 1 ∨ a = -1 := by
    have : (a - 1) * (a + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hb' : b = 1 ∨ b = -1 := by
    have : (b - 1) * (b + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact ⟨stBound_1x1, not_stBound_1x1⟩
  · exact ⟨stBound_1xm1, not_stBound_1xm1⟩
  · exact ⟨stBound_m1x1, not_stBound_m1x1⟩
  · exact ⟨stBound_m1xm1, not_stBound_m1xm1⟩
"""
open("GolDensity/DiagonalSpeed.lean", "w").write("\n".join(imports) + "\n" + hdr + "".join(body) + final)
print("wrote GolDensity/DiagonalSpeed.lean")
