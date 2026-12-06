import GolDensity.StripS69d1Edges
import GolDensity.StripS69bSound

/-!
# (L3) The 69 classes at extension depth 1: the strip bound with slack 1/68, end to end

The exported certificate `S69d1T` (`StripS69d1`, Edges in `StripS69d1Edges`) and the soundness of its
skeleton (`S69b_sound`, `StripS69bSound`) give, through `TabCert2.density_of_sound`, the strip bound
with `η = 1/68` for every configuration whose windows lie in the 69 classes.
-/

namespace StripRegular

theorem S69d1_phi_abs (k g : ℕ) : |(S69d1T.phi k g : ℝ)| ≤ 2 ^ 36 :=
  NTree.getZ_abs _ _ _ _ _ (by norm_num)

/-- **The 69 classes, depth-1 extension skeleton**: for every width `w + 1`, density eventually at most
`1/2 + (C + η (w + 1)) / (2 (w + 1)) + ε` with `η = 1/68`. -/
theorem S69d1_density (x : Config) (hx : WinOK S69d1T.vlist x) (w : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + ((S69d1T.C : ℝ) / S69d1T.D + (S69d1T.eta : ℝ) / S69d1T.D * (w + 1)) /
        (2 * (w + 1 : ℕ)) + ε :=
  S69d1T.density_of_sound (by decide) S69d1_edges S69b_sound (2 ^ 36) S69d1_phi_abs
    (fun _ => by show |((0 : ℤ) : ℝ)| ≤ _; norm_num) (by decide) (by decide) x hx w

theorem S69d1_eta : (S69d1T.eta : ℝ) / S69d1T.D = 1 / 68 := by
  show ((262144 : ℤ) : ℝ) / (17825792 : ℕ) = 1 / 68
  norm_num

end StripRegular
