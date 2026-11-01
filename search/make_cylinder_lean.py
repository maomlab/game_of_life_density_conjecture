"""Write GolDensity/Cylinder.lean from the exported cylinder certificates (gcert_export.py cyl ...).
usage: python3 search/make_cylinder_lean.py H1 H2 H3 ...   (run from the repository root)"""
import os
import sys

names = sys.argv[1:]
imports, body = ["import GolDensity.General"], []
for nm in names:
    mod, name = f"CertCyl{nm}", f"certCyl{nm}"
    files = sorted(f for f in os.listdir("GolDensity/Certs") if f.startswith(mod + "Bnb"))
    imports += [f"import GolDensity.Certs.{mod}Data"]
    imports += [f"import GolDensity.Certs.{f[:-5]}" for f in files]
    comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
    a = int(nm[1:])
    vec = f"({a}, 0)" if nm[0] == "H" else f"(0, {a})"
    which = "horizontal" if nm[0] == "H" else "vertical"
    body.append(f"""
theorem {name}_static : {name}.checkStatic = true := by decide +kernel

{comb}
theorem {name}_sound : {name}.Sound := {name}.sound {name}_static {name}_bnb

theorem {name}_valid : {name}.base.validS {name}.s = true := by
  have h := {name}_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem {name}_life : {name}.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with {which} period {a} have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_{nm.lower()} (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + {vec}) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic {name} {name}_valid {name}_sound rfl {name}_life
    p hp x hx hsx
  have hc : ({name}.base.c : ℝ) / {name}.base.den = 1 / 2 := by
    norm_num [{name}, {name}Base]
  simpa only [hc] using h
""")
hdr = """
/-!
# The conjecture for oscillators with a short period vector

An oscillator that is invariant under the translation by `(a, 0)` (or `(0, a)`) lives on a
cylinder of circumference `a`.  For such oscillators a certificate on a window of 3 rows and 2
generations wrapping once around the cylinder already gives exactly `1/2`
(`search/gcert_export.py`, checked by branch and bound through `GolDensity/General.lean`).  So the
oscillator density conjecture holds, for every time period, for all oscillators with one of these
period vectors.  For `a = 1` (every row constant) Life acts on the rows as elementary rule 22.
-/

set_option maxRecDepth 100000
"""
open("GolDensity/Cylinder.lean", "w").write("\n".join(imports) + "\n" + hdr + "".join(body))
print("wrote GolDensity/Cylinder.lean with", names)
