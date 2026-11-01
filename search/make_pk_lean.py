"""Write GolDensity/Period{k}.lean from the exported period-k certificate (pk_export_struct.py).
usage: python3 search/make_pk_lean.py 3   (run from the repository root)"""
import os
import re
import sys
from fractions import Fraction as F

k = int(sys.argv[1])
mod, name = f"CertP{k}", f"certP{k}"
files = sorted(f for f in os.listdir("GolDensity/Certs") if re.fullmatch(mod + r"Bnb\d+\.lean", f))
imports = ["import GolDensity.SpaceTime", f"import GolDensity.Certs.{mod}Data"] + \
          [f"import GolDensity.Certs.{f[:-5]}" for f in files]
data = open(f"GolDensity/Certs/{mod}Data.lean").read()
c = int(re.search(r"^  c := (\d+)", data, re.M).group(1))
den = int(re.search(r"^  den := (\d+)", data, re.M).group(1))
val = F(c, den)
assert val == F(1, 2)
comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
src = "\n".join(imports) + f"""

/-!
# The oscillator density conjecture for period {k}

A certificate on the window of {k} generations of a `3 × 3` block, with the Life constraints of
the last generation wrapping around to the first (`GolDensity/SpaceTime.lean` with the
space-time period vector `(0, 0, {k})`; data from `search/pk_export_struct.py`, transfer
tables split by generation).  Its value is exactly `1/2`, so every oscillator whose period
divides `{k}` has density at most `1/2`.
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

/-- **Oscillators whose period divides `{k}` have density at most `1/2`**, phase-averaged over
any period `p`. -/
theorem oscillator_density_le_half_of_period_dvd_{k} (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (h{k} : life^[{k}] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := SCert.oscillator_density_le {name} {name}_valid {name}_sound {name}_life
    p hp x hx (0, 0) {k} rfl (fun w => by rw [h{k}, Prod.mk_zero_zero, add_zero])
  have hc : ({name}.base.c : ℝ) / {name}.base.den = 1 / 2 := by
    norm_num [{name}, {name}Base]
  simpa only [hc] using h

/-- **The oscillator density conjecture for period {k}.** -/
theorem oscillator_density_period{k} (x : Config) (hx : life^[{k}] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x {k} v n ≤ 1 / 2 + ε :=
  oscillator_density_le_half_of_period_dvd_{k} {k} (by norm_num) x hx hx
"""
open(f"GolDensity/Period{k}.lean", "w").write(src)
print(f"wrote GolDensity/Period{k}.lean ({len(files)} prefix modules)")

# the density-plus-activity certificate (pk_act_export.py), if present
amod, aname = f"CertP{k}Act", f"certP{k}Act"
if os.path.exists(f"GolDensity/Certs/{amod}Data.lean"):
    adata = open(f"GolDensity/Certs/{amod}Data.lean").read()
    i0, i1, kappa = map(int, re.search(r"extra := \[⟨\[(\d+), (\d+)\], flipTreeZ (\d+)⟩\]", adata).groups())
    ratio = F(kappa, den)
    assert ratio.numerator == 1
    q = ratio.denominator
    afiles = sorted(f for f in os.listdir("GolDensity/Certs") if re.fullmatch(amod + r"Bnb\d+\.lean", f))
    aimports = ["import GolDensity.SpaceTimeAct", f"import GolDensity.Certs.{amod}Data"] + \
               [f"import GolDensity.Certs.{f[:-5]}" for f in afiles]
    acomb = open(f"GolDensity/Certs/{amod}Combine.txt").read()
    asrc = "\n".join(aimports) + f"""

/-!
# Period {k}: changing state costs density

The period-{k} certificate (`GolDensity/Period{k}.lean`) with the extra factor
`{kappa} [P(0) ≠ P(0 + e₃)]` (`den = {den}`), checked by branch and bound
(`search/pk_act_export.py`).  So a period-{k} oscillator satisfies
`density + activity / {q} ≤ 1/2`: only still lifes can reach density `1/2`.
-/

set_option maxRecDepth 100000

theorem {aname}_static : {aname}.checkStatic = true := by decide +kernel

{acomb}
theorem {aname}_sound : {aname}.Sound := {aname}.sound {aname}_static {aname}_bnb

theorem {aname}_valid : {aname}.base.validT {aname}.S = true := by
  have h := {aname}_static
  simp only [SCertX.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem {aname}_life : {aname}.base.cons.all (fun K => K.kind == .life) = true := by
  decide +kernel

/-- **Period {k}: density plus `1/{q}` of the activity is at most `1/2`.**  The activity is
the fraction of cell-steps at which a cell changes state. -/
theorem oscillator_density_add_activity_period{k} (x : Config) (hx : life^[{k}] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x {k} v n + phaseAvgActivity x {k} v n / {q} ≤ 1 / 2 + ε := by
  have h := SCertX.oscillator_density_add_activity_le {aname} {aname}_valid {aname}_sound
    {kappa} {i0} {i1} rfl (by decide +kernel) (by decide +kernel) {aname}_life {k} (by norm_num) x hx
    (0, 0) {k} rfl (fun w => by rw [hx, Prod.mk_zero_zero, add_zero])
  have hc : ({aname}.base.c : ℝ) / {aname}.base.den = 1 / 2 := by
    norm_num [{aname}, {name}Base]
  have hk : (({kappa} : ℤ) : ℝ) / {aname}.base.den = 1 / {q} := by
    norm_num [{aname}, {name}Base]
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have := hN n hn v
  rw [hc, hk] at this
  linarith
"""
    open(f"GolDensity/Period{k}Act.lean", "w").write(asrc)
    print(f"wrote GolDensity/Period{k}Act.lean ({len(afiles)} prefix modules)")
