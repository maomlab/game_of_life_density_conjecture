"""Write GolDensity/SpaceTimeEven.lean: the non-primitive space-time vectors (a, b, 2) with a, b
even and (a, b) != (0, 0), from the certificates of st_export.py (re-keyed factors,
GolDensity/SpaceTimeR.lean), and the umbrella theorem for every (a, b, k), k <= 2, within the
speed of light, except (0, 0, 2).
usage: python3 search/make_st_even_lean.py   (run from the repository root)"""
import os
import re
from fractions import Fraction as F

TAGS = ["2x0x2", "0x2x2", "m2x0x2", "0xm2x2", "2x2x2", "2xm2x2", "m2x2x2", "m2xm2x2"]
imports = ["import GolDensity.SpaceTimeR", "import GolDensity.SpaceTimeSharp"]
body = []
for tag in TAGS:
    mod, name = f"CertST{tag}", f"certST{tag}"
    files = sorted(f for f in os.listdir("GolDensity/Certs") if re.fullmatch(mod + r"Bnb\d+\.lean", f))
    imports += [f"import GolDensity.Certs.{mod}Data"] + [f"import GolDensity.Certs.{f[:-5]}" for f in files]
    data = open(f"GolDensity/Certs/{mod}Data.lean").read()
    c = int(re.search(r"^  c := (\d+)", data, re.M).group(1))
    den = int(re.search(r"^  den := (\d+)", data, re.M).group(1))
    assert F(c, den) == F(1, 2)
    a, b, k = (int(t.replace("m", "-")) for t in tag.split("x"))
    comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
    body.append(f"""
/-! ### `({a}, {b}, {k})` -/

theorem {name}_static : {name}.checkStaticR = true := by decide +kernel

{comb}
theorem {name}_sound : {name}.Sound := {name}.soundR {name}_static {name}_bnb

theorem {name}_valid : {name}.base.validT {name}.S = true := by
  have h := {name}_static
  simp only [SCert.checkStaticR, Bool.and_eq_true] at h
  exact h.1.1

theorem {name}_life : {name}.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

theorem stBound_{tag} : STBound ({a}, {b}) {k} (1 / 2) := by
  intro p hp x hx hsx
  have h := SCert.oscillator_density_le {name} {name}_valid {name}_sound {name}_life
    p hp x hx ({a}, {b}) {k} rfl hsx
  have hc : ({name}.base.c : ℝ) / {name}.base.den = 1 / 2 := by
    norm_num [{name}, {name}Base]
  simpa only [hc] using h
""")

alts = "\n".join(f"    | exact stBound_{t}" for t in TAGS)
hdr = """
/-!
# Oscillators that reappear translated: the non-primitive vectors

`oscillator_density_le_half_of_st_period` needs `gcd(a, b, k) = 1`.  For `k = 2` this leaves out
the vectors `(a, b, 2)` with `a, b` even: `(±2, 0, 2)`, `(0, ±2, 2)`, `(±2, ±2, 2)` (and
`(0, 0, 2)`, which is every period-2 oscillator).  Their classes modulo `S` form a group with
torsion, so no window order is kept by the wrapping time transfer that their certificates need
(without it the `3 × 3 × 2` window gives `0.5072`); the factors are re-keyed instead
(`GolDensity/SpaceTimeR.lean`).  With these eight certificates the bound `1/2` holds for every
oscillator whose first or second generation is a translate of itself by a vector within the speed
of light, except for the pure period-2 case `(0, 0, 2)`, and it is attained unless the vector is
diagonal, `(±1, ±1)`.
-/

set_option maxRecDepth 100000
"""
final = f"""
/-- **Oscillators that reappear translated after one or two generations.**  If the `k`-th
generation of an oscillator `x` (`k ∈ {{1, 2}}`) is its own translate by `(a, b)`, with
`|a|, |b| ≤ k`, then the density of `x` is at most `1/2`, unless `(a, b, k) = (0, 0, 2)` (which
would be every period-2 oscillator). -/
theorem oscillator_density_le_half_of_translate (a b : ℤ) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (ha : |a| ≤ k) (hb : |b| ≤ k) (hne : ¬ (k = 2 ∧ a = 0 ∧ b = 0)) :
    STBound (a, b) k (1 / 2) := by
  by_cases hprim : k = 2 → ¬ (2 ∣ a ∧ 2 ∣ b)
  · exact fun p hp x hx hsx =>
      oscillator_density_le_half_of_st_period a b k hk ha hb hprim p hp x hx hsx
  push Not at hprim
  obtain ⟨rfl, hae, hbe⟩ := hprim
  push_cast at ha hb
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  interval_cases a <;> interval_cases b <;>
    first
    | (exfalso; omega)
{alts}

/-- **Sharpness.**  For the vectors of `oscillator_density_le_half_of_translate` other than the
diagonal ones `(±1, ±1)`, the maximal density is exactly `1/2`. -/
theorem st_translate_density_sup (a b : ℤ) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (ha : |a| ≤ k) (hb : |b| ≤ k) (hne : ¬ (k = 2 ∧ a = 0 ∧ b = 0))
    (hnd : ¬ (a ^ 2 = 1 ∧ b ^ 2 = 1)) :
    STBound (a, b) k (1 / 2) ∧ ∀ c : ℝ, c < 1 / 2 → ¬ STBound (a, b) k c := by
  refine ⟨oscillator_density_le_half_of_translate a b k hk ha hb hne, fun c hc => ?_⟩
  rcases Int.emod_two_eq_zero_or_one a with hae | hao
  · exact not_stBound_of_still stripes _ k life_stripes (stripes_shift a b hae) 2 (by norm_num)
      phaseAvgDensity_stripes c hc
  rcases Int.emod_two_eq_zero_or_one b with hbe | hbo
  · exact not_stBound_of_still hstripes _ k life_hstripes (hstripes_shift a b hbe) 2 (by norm_num)
      density_hstripes c hc
  exfalso
  apply hnd
  have hk2 : (k : ℤ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have ha' : a = 1 ∨ a = -1 := by omega
  have hb' : b = 1 ∨ b = -1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num
"""
open("GolDensity/SpaceTimeEven.lean", "w").write("\n".join(imports) + "\n" + hdr + "".join(body) + final)
print("wrote GolDensity/SpaceTimeEven.lean")
