"""Write GolDensity/VPeriod<P>.lean: the theorem for period-2 oscillators with vertical period P
from the certificate modules of vper_cert.py (CertVper<P>Data, CertVper<P>Bnb*, the combine text).
usage: python3 vper_lean.py P FILES   (run from search/)"""
import sys

p, files = int(sys.argv[1]), int(sys.argv[2])
name = f"certVper{p}"
combine = open(f"../GolDensity/Certs/CertVper{p}Combine.txt").read()
imports = "\n".join(["import GolDensity.TwistedP2Core", f"import GolDensity.Certs.CertVper{p}Data"] +
                    [f"import GolDensity.Certs.CertVper{p}Bnb{f}" for f in range(files)])
src = f"""{imports}

/-!
# Period-2 oscillators with vertical period {p}

A period-2 oscillator invariant under the translation by `(0, {p})` lives on a cylinder of
circumference {p}.  The certificate (`search/vper_cert.py {p}`) uses a window of three columns of
the cylinder, all {p} rows and both generations, with `life` and `lifeBack` constraints taken
modulo `(0, {p})`; its horizontal transfer is minus the heaviest-walk potential of the graph of
column pairs (`search/vper_tight.c`), and a vertical and a time transfer spread the objective over
the middle column and both generations.  The value is exactly `1/2`.
-/

open Finset

set_option maxRecDepth 100000

theorem {name}_static : {name}.checkStatic = true := by decide +kernel

{combine}
theorem {name}_sound : {name}.Sound := {name}.sound {name}_static {name}_bnb

theorem {name}_valid : {name}.base.validS {name}.s = true := by
  have h := {name}_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem {name}_kind :
    {name}.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

/-- **Period-2 oscillators with vertical period {p} have density at most `1/2`.** -/
theorem period2_density_le_half_of_vperiod{p} : DensBound2 (0, {p}) (1 / 2) := by
  intro x hx hsx
  have h := GCert.period2_density_le_periodic {name} {name}_valid {name}_sound rfl {name}_kind
    x hx hsx
  have hc : ({name}.base.c : ℝ) / {name}.base.den = 1 / 2 := by
    norm_num [{name}, {name}Base]
  simpa only [hc] using h

/-- The same for horizontal period {p}. -/
theorem period2_density_le_half_of_hperiod{p} : DensBound2 ({p}, 0) (1 / 2) := by
  simpa [swapXY] using period2_density_le_half_of_vperiod{p}.swapXY
"""
open(f"../GolDensity/VPeriod{p}.lean", "w").write(src)
print(f"wrote GolDensity/VPeriod{p}.lean")
