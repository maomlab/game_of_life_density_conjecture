import GolDensity.GlueFamily2x1
import GolDensity.GlueFamily3x1
import GolDensity.GlueFamily3x2
import GolDensity.GlueFamily4x1
import GolDensity.GlueFamily5x1

/-!
# Glue costs density in the translation families with `|a| + |b| ≤ 6`

A `3 × 3` pair window is glue if it is not one of the `1191` allowed windows of `glueAllowed`
(`GolDensity/GlueFamily.lean`).  In the translation families with `|a| + |b| ≤ 6` (up to the grid
symmetries; `(1, 0)` and `(1, 1)` carry no glue) every period-2 history pays for its glue:
its density is at most `1/2 - κ φ`, where `φ` is the fraction of its pair windows (both phase
orders) that are glue and `κ` is the exact constant of the family (`search/p2_kappa_family_cert.py`):
`1/14` for `(2, 1)`, `1/50` for `(3, 1)`, `1/26` for `(3, 2)`, `1/48` for `(4, 1)` and `1/42` for
`(5, 1)`.  The constants are sharp: each is attained by a periodic glue crystal of the family.
-/

/-- **Glue costs density in the translation families with `|a| + |b| ≤ 6`.** -/
theorem glueBound2_families :
    GlueBound2 (2, 1) (1 / 14) ∧ GlueBound2 (3, 1) (1 / 50) ∧ GlueBound2 (3, 2) (1 / 26) ∧
      GlueBound2 (4, 1) (1 / 48) ∧ GlueBound2 (5, 1) (1 / 42) :=
  ⟨glueBound2_2x1, glueBound2_3x1, glueBound2_3x2, glueBound2_4x1, glueBound2_5x1⟩
