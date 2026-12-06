import GolDensity.StripS69d4Density
import GolDensity.StripS69Classes

/-!
# (L3) Sector theorem: the 69 window classes have density at most one half

`S69_density_half` (from the exact depth-4 extension-skeleton certificate) and `S69_winOK` (the
window tables of the certificate contain the 69 classes) give the sector theorem in terms of pair
windows: a configuration all of whose pair windows (3×3 block, both generations) lie in the
69 classes named by `S69reps` has phase-averaged density (period 2) at most `1/2 + ε` on all large
squares, uniformly in the position.  This is the first all-width regular strip certificate of density
exactly `1/2` on a sector (ROADMAP G.3).
-/

namespace StripRegular

/-- **Sector theorem for the 69 classes.**  If every pair window of `x` lies in one of the 69 window
classes of the 3×10 optimum, then for every `ε > 0` the phase-averaged density of `x` (period 2) on
every square of side `n ≥ N` is at most `1/2 + ε`. -/
theorem S69_sector_density_half (x : Config) (hx : ∀ j i : ℤ, InS69 (winCode x j i)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε :=
  S69_density_half x (S69_winOK x hx)

end StripRegular
