import GolDensity.StripOsc6Final
import GolDensity.StripMarkedOrbit

/-!
# Every configuration of Life has long-time average density at most 0.502217874 (2026-12-30)

The certificate `Osc6` (`StripOsc6Final.lean`) proves this for oscillators.  No period is needed (`MPack.longtime_of_pack`).

Like `OrbitDensity.lean` this file is not part of the default build: it needs the generated modules `StripOsc6*.lean` (`results/lean-all-Osc6`).
-/

namespace StripRegular

/-- **The long-time average.**  For every `ε` there are `T₀` and `N`, the same for all configurations, periodic or not, such that the density averaged over the
first `T ≥ T₀` generations is at most `0.502217874 + ε` in every box of side `n ≥ N`. -/
theorem longtime_density_Osc6 :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ N : ℕ, ∀ T ≥ T₀, ∀ n ≥ N, ∀ (x : Config) (v : ℤ × ℤ),
      phaseAvgDensity x T v n ≤ 502217874 / 1000000000 + ε := by
  intro ε hε
  obtain ⟨T₀, N, h⟩ := MPack.longtime_of_pack Osc6 (by decide +kernel) (by decide +kernel) Osc6_start Osc6_Sall
    (fun a ha => List.all_eq_true.mp Osc6_next a (List.mem_range.mpr ha)) Osc6_Vall Osc6_Wall Osc6_Aall ε hε
  refine ⟨T₀, N, fun T hT n hn x v => (h T hT n hn x v).trans ?_⟩
  have e : (1 / 2 : ℝ) + (Osc6.eta : ℝ) / Osc6.D / 2 ≤ 502217874 / 1000000000 := by
    show (1 / 2 : ℝ) + ((297678 : ℕ) : ℝ) / ((67108864 : ℕ) : ℝ) / 2 ≤ 502217874 / 1000000000
    norm_num
  linarith

end StripRegular

#print axioms StripRegular.longtime_density_Osc6
