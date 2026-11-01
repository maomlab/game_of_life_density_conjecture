"""Write GolDensity/SpaceTimeCerts.lean from the exported space-time certificates (st_export.py).
usage: python3 search/make_st_lean.py 0x0x1 1x0x1 ...   (run from the repository root)"""
import os
import re
import sys
from fractions import Fraction as F

tags = sys.argv[1:]
imports = ["import GolDensity.SpaceTime"]
body = []
for tag in tags:
    mod, name = f"CertST{tag}", f"certST{tag}"
    files = sorted(f for f in os.listdir("GolDensity/Certs") if f.startswith(mod + "Bnb"))
    imports += [f"import GolDensity.Certs.{mod}Data"] + [f"import GolDensity.Certs.{f[:-5]}" for f in files]
    data = open(f"GolDensity/Certs/{mod}Data.lean").read()
    c = int(re.search(r"^  c := (\d+)", data, re.M).group(1))
    den = int(re.search(r"^  den := (\d+)", data, re.M).group(1))
    val = F(c, den)
    a, b, k = (int(t.replace("m", "-")) for t in tag.split("x"))
    comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
    thm = f"oscillator_density_le_of_st_period_{tag}"
    body.append(f"""
theorem {name}_static : {name}.checkStatic = true := by decide +kernel

{comb}
theorem {name}_sound : {name}.Sound := {name}.sound {name}_static {name}_bnb

theorem {name}_valid : {name}.base.validT {name}.S = true := by
  have h := {name}_static
  simp only [SCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem {name}_life : {name}.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators whose `{k}`-th generation is their translate by `({a}, {b})` have density at most
`{val}`. -/
theorem {thm} (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, (life^[{k}] x) (w + ({a}, {b})) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ {val.numerator} / {val.denominator} + ε := by
  have h := SCert.oscillator_density_le {name} {name}_valid {name}_sound {name}_life
    p hp x hx ({a}, {b}) {k} rfl hsx
  have hc : ({name}.base.c : ℝ) / {name}.base.den = {val.numerator} / {val.denominator} := by
    norm_num [{name}, {name}Base]
  simpa only [hc] using h
""")
ALL = [f"{a}x{b}x1" for a in (-1, 0, 1) for b in (-1, 0, 1)] + \
      [f"{a}x{b}x2" for a in range(-2, 3) for b in range(-2, 3) if a % 2 or b % 2]
ALL = [t.replace("-", "m") for t in ALL]
if all(t in tags for t in ALL):
    alts = "\n".join(f"    | exact oscillator_density_le_of_st_period_{t} p hp x hx hsx" for t in ALL)
    body.append(f"""
/-- **Oscillators that reappear translated after one or two generations.**  Let `x` be an
oscillator whose `k`-th generation is its own translate by `(a, b)`, where `k ∈ {{1, 2}}`,
`|a|, |b| ≤ k` (at most the speed of light) and `(a, b, k)` is primitive (for `k = 2`, `a` or `b`
is odd).  Then the density of `x` is at most `1/2`.  For `(a, b, k) = (0, 0, 1)` these are the
still lifes; the excluded vector `(0, 0, 2)` would be all period-2 oscillators. -/
theorem oscillator_density_le_half_of_st_period (a b : ℤ) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (ha : |a| ≤ k) (hb : |b| ≤ k) (hprim : k = 2 → ¬ (2 ∣ a ∧ 2 ∣ b))
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x)
    (hsx : ∀ w, (life^[k] x) (w + (a, b)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  rcases hk with rfl | rfl <;> push_cast at ha hb <;>
    obtain ⟨ha1, ha2⟩ := abs_le.mp ha <;> obtain ⟨hb1, hb2⟩ := abs_le.mp hb <;>
    interval_cases a <;> interval_cases b <;>
    first
    | (exfalso; apply hprim rfl; constructor <;> norm_num; done)
{alts}
""")

hdr = """
/-!
# Oscillators with a space-time period vector: certificates

Each certificate below (`search/st_export.py`, checked by branch and bound through
`GolDensity/SpaceTime.lean`) bounds the density of the oscillators whose `k`-th generation is
their own translate by `(a, b)`.  The window is `k` layers of a `3 × 3` block, with every
reference taken modulo `(a, b, k)`.
-/

set_option maxRecDepth 100000
"""
open("GolDensity/SpaceTimeCerts.lean", "w").write("\n".join(imports) + "\n" + hdr + "".join(body))
print("wrote GolDensity/SpaceTimeCerts.lean with", tags)
