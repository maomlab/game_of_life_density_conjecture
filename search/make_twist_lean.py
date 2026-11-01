"""Write GolDensity/Twisted.lean from the exported twisted certificates (gcert_export.py twist ...),
plus the exact value 3/8 for oscillators invariant under the diagonal translation (1, 1).
usage: python3 search/make_twist_lean.py 1x1 1xm1 1x2 ...   (run from the repository root)"""
import os
import re
import sys
from fractions import Fraction as F

tags = sys.argv[1:]
imports = ["import GolDensity.General", "import GolDensity.PhaseCounterexample"]
body = []
for tag in tags:
    mod, name = f"CertTw{tag}", f"certTw{tag}"
    files = sorted(f for f in os.listdir("GolDensity/Certs") if f.startswith(mod + "Bnb"))
    imports += [f"import GolDensity.Certs.{mod}Data"] + [f"import GolDensity.Certs.{f[:-5]}" for f in files]
    data = open(f"GolDensity/Certs/{mod}Data.lean").read()
    c = int(re.search(r"^  c := (\d+)", data, re.M).group(1))
    den = int(re.search(r"^  den := (\d+)", data, re.M).group(1))
    val = F(c, den)
    a, b = (int(t.replace("m", "-")) for t in tag.split("x"))
    comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
    thm = f"oscillator_density_le_of_period_{tag}"
    body.append(f"""
theorem {name}_static : {name}.checkStatic = true := by decide +kernel

{comb}
theorem {name}_sound : {name}.Sound := {name}.sound {name}_static {name}_bnb

theorem {name}_valid : {name}.base.validS {name}.s = true := by
  have h := {name}_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem {name}_life : {name}.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `({a}, {b})` have density at most `{val}`. -/
theorem {thm} (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + ({a}, {b})) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ {val.numerator} / {val.denominator} + ε := by
  have h := GCert.oscillator_density_le_periodic {name} {name}_valid {name}_sound rfl {name}_life
    p hp x hx hsx
  have hc : ({name}.base.c : ℝ) / {name}.base.den = {val.numerator} / {val.denominator} := by
    norm_num [{name}, {name}Base]
  simpa only [hc] using h
""")

TILES = [4765248520251902340, 14114827106351189895, 2599150398596026440, 4331916967358361720]
witness = f"""
/-! ### The diagonal case is exact: `3/8`

The period-4 oscillator `diagX 0` below (diagonal stripes, from the enumeration of the torus
`ℤ² / ⟨(8,0),(1,1)⟩`) is invariant under `(1, 1)` and has phases of density `1/4, 1/2, 1/4, 1/2`,
so its average density is `3/8`. -/

def diagTiles : List ℕ := [{", ".join(map(str, TILES))}, {TILES[0]}]

def diagX (k : ℕ) : Config := perConfig 8 8 (diagTiles.getD k 0)

set_option maxHeartbeats 0 in
theorem diag_steps : ∀ k ∈ range 4, ∀ a ∈ range 8, ∀ c ∈ range 8,
    life (diagX k) ((a : ℤ), (c : ℤ)) = diagX (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem life_diagX (k : ℕ) (hk : k < 4) : life (diagX k) = diagX (k + 1) :=
  life_perConfig_eq 8 8 _ _ (by norm_num) (by norm_num) (diag_steps k (Finset.mem_range.mpr hk))

theorem iterate_diagX : ∀ k ≤ 4, life^[k] (diagX 0) = diagX k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_diagX k (by omega)]

theorem diagX_period : life^[4] (diagX 0) = diagX 0 := by
  rw [iterate_diagX 4 le_rfl]; rfl

set_option maxHeartbeats 0 in
theorem diag_shift_tile : ∀ a ∈ range 8, ∀ c ∈ range 8,
    diagX 0 ((a : ℤ) + 1, (c : ℤ) + 1) = diagX 0 ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem diagX_shift (w : ℤ × ℤ) : diagX 0 (w + (1, 1)) = diagX 0 w := by
  have h1 : diagX 0 (w + (1, 1)) = diagX 0 ((w.1 % 8) + 1, (w.2 % 8) + 1) := by
    have := perConfig_add 8 8 (diagTiles.getD 0 0) w (1, 1)
    simpa [diagX, Prod.mk_add_mk] using this
  have h2 : diagX 0 w = diagX 0 (w.1 % 8, w.2 % 8) := perConfig_mod 8 8 _ w
  have e1 : 0 ≤ w.1 % 8 := Int.emod_nonneg _ (by norm_num)
  have e2 : 0 ≤ w.2 % 8 := Int.emod_nonneg _ (by norm_num)
  have l1 : w.1 % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have l2 : w.2 % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have := diag_shift_tile (w.1 % 8).toNat (by simp; omega) (w.2 % 8).toNat (by simp; omega)
  rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e2] at this
  rw [h1, h2, this]

set_option maxHeartbeats 0 in
theorem liveCount_diagX (k : ℕ) (hk : k < 4) (n : ℕ) :
    (liveCount (diagX k) (box (0, 0) (8 * n)) : ℝ) = (if k % 2 = 0 then 16 else 32) * n ^ 2 := by
  have h : ∀ k < 4, ∑ i ∈ range 8, ∑ j ∈ range 8,
      (if diagX k ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = if k % 2 = 0 then 16 else 32 := by
    decide +kernel
  have := liveCount_perConfig 8 8 (diagTiles.getD k 0) 8 _ dvd_rfl dvd_rfl (h k hk) n
  rw [diagX, this]
  split_ifs <;> push_cast <;> ring

theorem density_diagX (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgDensity (diagX 0) 4 (0, 0) (8 * n) = 3 / 8 := by
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [iterate_diagX 0 (by norm_num), iterate_diagX 1 (by norm_num), iterate_diagX 2 (by norm_num),
    iterate_diagX 3 (by norm_num), liveCount_diagX 0 (by norm_num), liveCount_diagX 1 (by norm_num),
    liveCount_diagX 2 (by norm_num), liveCount_diagX 3 (by norm_num)]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  norm_num
  field_simp
  ring

/-- **Oscillators invariant under the diagonal translation: the maximal density is exactly
`3/8`.**  Every such oscillator has density at most `3/8`, and no smaller constant works. -/
theorem diagonal_oscillator_density_sup :
    (∀ p : ℕ, 0 < p → ∀ x : Config, life^[p] x = x → (∀ w, x (w + (1, 1)) = x w) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 3 / 8 + ε) ∧
    ∀ c : ℝ, c < 3 / 8 → ¬ ∀ p : ℕ, 0 < p → ∀ x : Config, life^[p] x = x →
      (∀ w, x (w + (1, 1)) = x w) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
        phaseAvgDensity x p v n ≤ c + ε := by
  refine ⟨oscillator_density_le_of_period_1x1, fun c hc h => ?_⟩
  obtain ⟨N, hN⟩ := h 4 (by norm_num) (diagX 0) diagX_period diagX_shift ((3 / 8 - c) / 2)
    (by linarith)
  have h1 := hN (8 * (N + 1)) (by omega) (0, 0)
  rw [density_diagX (N + 1) (by omega)] at h1
  linarith
"""
hdr = """
/-!
# Oscillators invariant under a twisted translation

For a translation `s = (a, b)` with `b ≠ 0`, the classes of `ℤ² / ⟨s⟩` are represented by cells
`d e + m s'` (`search/twist.py`), and a window of two generations of representatives wraps around
the quotient: every neighbour of a representative differs from the representative of its class by
a multiple of `s` (accepted by `perEq`).  Certificates of 14–22 cells give exactly `1/2` for
`(1, ±2)`, `(2, ±1)`, `(1, ±3)`, `(3, ±1)`, `(2, ±2)`, `(2, ±3)` and `(3, ±2)`, and exactly `3/8` for
the diagonal translations `(1, ±1)`, where `3/8` is attained.
-/

open Finset

set_option maxRecDepth 100000
"""
extra = witness if "1x1" in tags else ""
open("GolDensity/Twisted.lean", "w").write("\n".join(imports) + "\n" + hdr + "".join(body) + extra)
print("wrote GolDensity/Twisted.lean with", tags)
