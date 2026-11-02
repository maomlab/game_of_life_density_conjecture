"""Write GolDensity/TwistedP2.lean from the exported period-2 twisted certificates
(gcert_export.py twist2 ...): every period-2 oscillator invariant under one of the given translations
has density at most 1/2.  The (4, 1) family is covered for every period by ShortPeriod17.lean.  For a certificate of (p, q) with p > q > 0 it also writes the collecting
theorem for |s|^2 = p^2 + q^2: the other vectors (p, -q), (q, p), (q, -p) and the negatives follow by
the grid symmetries of GolDensity/Symmetry.lean.
usage: python3 search/make_twistp2_lean.py 5x1 [...]   (run from the repository root)"""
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

families = [(a * a + b * b, a, b) for (a, b) in vecs if a > b > 0]
for n2, p, q in families:
    t = vecs[(p, q)]
    body.append(f"""
/-- **Period-2 oscillators with a period vector of squared length `{n2}`.**  Every period-2
oscillator invariant under a translation `s` with `s.1² + s.2² = {n2}` (the vectors `(±{p}, ±{q})`
and `(±{q}, ±{p})`) has density at most `1/2`: the certificate for `({p}, {q})` and the grid
symmetries. -/
theorem period2_density_le_half_of_period_sq{n2} (s : ℤ × ℤ) (hs : s.1 ^ 2 + s.2 ^ 2 = {n2}) :
    DensBound2 s (1 / 2) := by
  obtain ⟨a, b⟩ := s
  simp only at hs
  have ha : -{p} ≤ a ∧ a ≤ {p} := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + {p + 1}), sq_nonneg (a - {p + 1})]
  have hb : -{p} ≤ b ∧ b ≤ {p} := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b + {p + 1}), sq_nonneg (b - {p + 1})]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have h1 : DensBound2 ({p}, {q}) (1 / 2) := period2_density_le_half_of_period_{t}
  have h2 : DensBound2 ({p}, -{q}) (1 / 2) := by simpa [flipY] using h1.flipY
  have h3 : DensBound2 ({q}, {p}) (1 / 2) := by simpa [swapXY] using h1.swapXY
  have h4 : DensBound2 ({q}, -{p}) (1 / 2) := by simpa [flipY, swapXY] using h1.flipY.swapXY.neg
  interval_cases a <;> interval_cases b <;>
    first
    | (norm_num at hs; done)
    | exact h1 | exact h2 | exact h3 | exact h4
    | exact h1.neg | exact h2.neg | exact h3.neg | exact h4.neg
""")

fam_doc = " and ".join(f"`(±{p}, ±{q})`, `(±{q}, ±{p})`" for _, p, q in families) or "the given vectors"
src = "\n".join(imports) + f"""

/-!
# Period-2 oscillators invariant under the twisted translations {fam_doc}

Beyond `oscillator_density_le_half_of_short_period17` (`|s|² ≤ 17`, every period).  For period 2
the twisted window of `search/twist.py` (two generations of the representatives with `|d| ≤ D`)
also carries `lifeBack` constraints (`period2=True`).  A configuration invariant under `(S, 1)` is
determined by one row, on which Life acts as a one-dimensional rule of radius `S + 1`; with
`D = S + 1` the transfer along `e` is a table on the de Bruijn states of that rule, and the
heaviest-walk potential of the window's transfer graph (weights: live cells at the centre over both
generations minus `1`) is an exact certificate with value `1/2`, found without linear programming
(`search/gcert_export.py twist2 S 1 1/2 ... S+1 pot`).  The grid symmetries of
`GolDensity/Symmetry.lean` carry it to the other vectors of the same length.
-/

open Finset

set_option maxRecDepth 100000
""" + "".join(body)
open("GolDensity/TwistedP2.lean", "w").write(src)
print(f"wrote GolDensity/TwistedP2.lean: {len(tags)} certificates, families {[f[0] for f in families]}")
