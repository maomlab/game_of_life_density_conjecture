"""Write GolDensity/TwistedP2.lean from the exported period-2 twisted certificates
(gcert_export.py twist2 ...): every period-2 oscillator invariant under one of the given translations
has density at most 1/2, plus collecting theorems for the families |s|^2 = 17 and |s|^2 = 26 when
all four of their vectors up to sign are given.
usage: python3 search/make_twistp2_lean.py 4x1 4xm1 1x4 1xm4 [5x1 5xm1 1x5 1xm5]   (from the repository root)"""
import os
import re
import sys
from fractions import Fraction as F

tags = sys.argv[1:]
imports = ["import GolDensity.TwistedP2Core"]
body, vecs = [], {}
for tag in tags:
    mod, name = f"CertTwP2{tag}", f"certTwP2{tag}"
    files = sorted((f for f in os.listdir("GolDensity/Certs") if re.fullmatch(mod + r"Bnb\d+\.lean", f)),
                   key=lambda f: int(f[len(mod) + 3:-5]))
    imports += [f"import GolDensity.Certs.{mod}Data"] + [f"import GolDensity.Certs.{f[:-5]}" for f in files]
    data = open(f"GolDensity/Certs/{mod}Data.lean").read()
    c = int(re.search(r"^  c := (\d+)", data, re.M).group(1))
    den = int(re.search(r"^  den := (\d+)", data, re.M).group(1))
    assert F(c, den) == F(1, 2)
    a, b = (int(t.replace("m", "-")) for t in tag.split("x"))
    vecs[(a, b)] = tag
    comb = open(f"GolDensity/Certs/{mod}Combine.txt").read()
    body.append(f"""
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

/-- Period-2 oscillators invariant under the translation by `({a}, {b})` have density at most `1/2`. -/
theorem period2_density_le_half_of_period_{tag} : DensBound2 ({a}, {b}) (1 / 2) := by
  intro x hx hsx
  have h := GCert.period2_density_le_periodic {name} {name}_valid {name}_sound rfl {name}_kind
    x hx hsx
  have hc : ({name}.base.c : ℝ) / {name}.base.den = 1 / 2 := by
    norm_num [{name}, {name}Base]
  simpa only [hc] using h
""")

families = []
for n2, (p, q) in ((17, (4, 1)), (26, (5, 1))):
    fam = [(p, q), (p, -q), (q, p), (q, -p)]
    if all(v in vecs for v in fam):
        families.append((n2, p, q, fam))
for n2, p, q, fam in families:
    t = [vecs[v] for v in fam]
    body.append(f"""
/-- **Period-2 oscillators with a period vector of squared length `{n2}`.**  Every period-2
oscillator invariant under a translation `s` with `s.1² + s.2² = {n2}` (the vectors `(±{p}, ±{q})`
and `(±{q}, ±{p})`) has density at most `1/2`. -/
theorem period2_density_le_half_of_period_sq{n2} (s : ℤ × ℤ) (hs : s.1 ^ 2 + s.2 ^ 2 = {n2}) :
    DensBound2 s (1 / 2) := by
  obtain ⟨a, b⟩ := s
  simp only at hs
  have ha : -{p} ≤ a ∧ a ≤ {p} := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + {p + 1}), sq_nonneg (a - {p + 1})]
  have hb : -{p} ≤ b ∧ b ≤ {p} := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b + {p + 1}), sq_nonneg (b - {p + 1})]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have h1 := period2_density_le_half_of_period_{t[0]}
  have h2 := period2_density_le_half_of_period_{t[1]}
  have h3 := period2_density_le_half_of_period_{t[2]}
  have h4 := period2_density_le_half_of_period_{t[3]}
  interval_cases a <;> interval_cases b <;>
    first
    | (norm_num at hs; done)
    | exact h1 | exact h2 | exact h3 | exact h4
    | exact h1.neg | exact h2.neg | exact h3.neg | exact h4.neg
""")

fam_doc = " and ".join(f"`(±{p}, ±{q})`, `(±{q}, ±{p})`" for _, p, q, _ in families) or "the given vectors"
src = "\n".join(imports) + f"""

/-!
# Period-2 oscillators invariant under the twisted translations {fam_doc}

The first translations beyond `oscillator_density_le_half_of_short_period` (`|s|² ≤ 16`).  For
period 2 the twisted window of `search/twist.py` (two generations of the representatives with
`|d| ≤ D`) also carries `lifeBack` constraints (`period2=True`), and the certificate LP has value
exactly `1/2` (`search/gcert_export.py twist2`).  The bound is the exact maximal cycle mean of the
one-dimensional rule that Life induces on configurations invariant under `(s, 1)`
(`search/p2_vector_maxmean.py`), and it is attained for `(4, 1)` by vertical stripes.
-/

open Finset

set_option maxRecDepth 100000
""" + "".join(body)
open("GolDensity/TwistedP2.lean", "w").write(src)
print(f"wrote GolDensity/TwistedP2.lean: {len(tags)} certificates, families {[f[0] for f in families]}")
