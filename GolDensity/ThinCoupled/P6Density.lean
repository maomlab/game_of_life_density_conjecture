import GolDensity.ThinCoupled.P6
import GolDensity.ThinCoupled.Sound

/-!
# Glue-free density bound from the 3x6 coupled certificate

`glue_free_density_le`: every configuration whose 3x3 pair windows (both generations) all lie in
the A2 allowed set has density at most `cn / D`, from `proto_ok` and the soundness theorem
`thinCoupled_sound`; the allowed set is that of the 3x6 prototype (`Proto6.allowed_rho`).
-/

namespace ThinCoupled.P6
open ThinCoupled

theorem glue_free_density_le (x : Config) (hx : ∀ i j : ℤ, Proto6.allowed (winCode x i j) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ (cn : ℝ) / D + ε :=
  thinCoupled_sound (k := 6) (by norm_num) (by norm_num [D]) (by norm_num [D]) Proto6.allowed_rho
    proto_ok x hx

end ThinCoupled.P6
