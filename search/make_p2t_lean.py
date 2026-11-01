"""Write GolDensity/Period2Thin.lean from a period-2 certificate of p2cert.py (CertP2C...).
usage: python3 search/make_p2t_lean.py w0 h0 w1 h1 [LEANFILE]   (run from the repository root)"""
import math
import os
import re
import sys
from fractions import Fraction as F

w0, h0, w1, h1 = (int(a) for a in sys.argv[1:5])
leanfile = sys.argv[5] if len(sys.argv) > 5 else "GolDensity/Period2Thin.lean"
mod, name = f"CertP2C{w0}{h0}{w1}{h1}", f"certP2C{w0}{h0}{w1}{h1}"
files = sorted(f for f in os.listdir("GolDensity/Certs") if re.fullmatch(mod + r"Bnb\d+\.lean", f))
imports = ["import GolDensity.SpaceTime", f"import GolDensity.Certs.{mod}Data"] + \
          [f"import GolDensity.Certs.{f[:-5]}" for f in files]
data = open(f"GolDensity/Certs/{mod}Data.lean").read()
c = int(re.search(r"^  c := (\d+)", data, re.M).group(1))
den = int(re.search(r"^  den := (\d+)", data, re.M).group(1))
val = F(c, den)
B = F(math.ceil(val * 10 ** 5), 10 ** 5)           # clean decimal bound >= c / den
assert val <= B
Bs = f"{B.numerator} / {B.denominator}"
comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
src = "\n".join(imports) + f"""

/-!
# Period 2: density at most `{float(B)}`

A certificate on a thin pair window: the first phase on a `{w0} × {h0}` block and the second on a
`{w1} × {h1}` block (columns × rows), with the Life constraints of the second phase wrapping
around to the first (`GolDensity/SpaceTime.lean` with the space-time period vector `(0, 0, 2)`;
data from `search/p2cert.py`, tables rounded to a grid and compressed, exact value
`{c}/{den}`).  Windows three columns wide are the most efficient period-2 windows we found, and
as their height grows their values converge to the true maximum (paper, `prop:thin`).
-/

set_option maxRecDepth 100000

theorem {name}_static : {name}.checkStatic = true := by decide +kernel

{comb}
theorem {name}_sound : {name}.Sound := {name}.sound {name}_static {name}_bnb

theorem {name}_valid : {name}.base.validT {name}.S = true := by
  have h := {name}_static
  simp only [SCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem {name}_life : {name}.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators whose period divides `2` have density at most `{float(B)}`**, phase-averaged
over any period `p`. -/
theorem oscillator_density_le_of_period_dvd_2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (h2 : life^[2] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ {Bs} + ε := by
  have h := SCert.oscillator_density_le {name} {name}_valid {name}_sound {name}_life
    p hp x hx (0, 0) 2 rfl (fun w => by rw [h2, Prod.mk_zero_zero, add_zero])
  have hc : ({name}.base.c : ℝ) / {name}.base.den ≤ {Bs} := by
    norm_num [{name}, {name}Base]
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn v => (hN n hn v).trans (by linarith)⟩

/-- **Period-2 oscillators have density at most `{float(B)}`.** -/
theorem oscillator_density_period2_le (x : Config) (hx : life^[2] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ {Bs} + ε :=
  oscillator_density_le_of_period_dvd_2 2 (by norm_num) x hx hx
"""
open(leanfile, "w").write(src)
print(f"wrote {leanfile} ({len(files)} prefix modules), bound {B} >= {c}/{den}")
