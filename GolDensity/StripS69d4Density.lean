import GolDensity.StripS69d4Edges
import GolDensity.StripS69aSound

/-!
# (L3) The 69 classes at extension depth 4: density at most one half, kernel-checked

The exact certificate with slack `η = 0` (`results/local/S69_depth4_exact_certificate.npz`, found by
rounding onto the tight subspace, compute roadmap G.3) is exported as `S69d4T` (`StripS69d4`); its
`Edges` conditions are checked in blocks (`StripS69d4Edges`), and the soundness of its skeleton (the
product of the depth-4 upward and downward extension automata) by the layered simulation
(`StripS69aSound`).  `TabCert2.density_half_of_sound` then gives density at most `1/2` for every
configuration whose windows lie in the 69 window classes of the 3×10 optimum.
-/

namespace StripRegular

theorem S69d4_phi_abs (k g : ℕ) : |(S69d4T.phi k g : ℝ)| ≤ 2 ^ 36 :=
  NTree.getZ_abs _ _ _ _ _ (by norm_num)

/-- **The 69 classes: density at most one half.**  Every configuration whose windows (column letters
of three rows, both generations, at three consecutive columns) all lie in the exported window lists
of the 69 classes has phase-averaged density (period 2) eventually at most `1/2 + ε`, for every
`ε > 0`, uniformly in the base point. -/
theorem S69_density_half (x : Config) (hx : WinOK S69d4T.vlist x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε :=
  S69d4T.density_half_of_sound (by decide) S69d4_edges S69a_sound (2 ^ 36) S69d4_phi_abs
    (fun _ => by show |((0 : ℤ) : ℝ)| ≤ _; norm_num) (by decide) rfl x hx

end StripRegular
