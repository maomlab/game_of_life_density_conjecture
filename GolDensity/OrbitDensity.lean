import GolDensity.StripOsc2Final
import GolDensity.StripOrbit

/-!
# Every configuration of Life has long-time average density at most 0.504732073

The certificate `Osc2` (`StripOsc2Final.lean`) proves this for oscillators.  No period is needed (`TabCert2W.orbit_timedW`): the same number
bounds the density of any configuration averaged over its first `T` generations, up to `33/(2T)`.

Like `Period2Half.lean` this file is not part of the default build: it needs the generated modules `StripOsc2*.lean`
(`results/lean-all-Osc2`).
-/

namespace StripRegular

/-- **Every configuration.**  In every large box, the density averaged over the generations `0, …, T - 1` is at most
`1/2 + 158782/(2·16777216) + 33/(2T) + ε`; how large the box must be depends on `ε` only. -/
theorem orbit_density_Osc2 :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Config) (T : ℕ), 0 < T → ∀ v : ℤ × ℤ,
      phaseAvgDensity x T v n ≤ 1 / 2 + (158782 : ℝ) / (2 * 16777216) + 33 / (2 * T) + ε := by
  intro ε hε
  have hD : Osc2TW.D = 16777216 := rfl
  have hη : Osc2TW.eta = 158782 := rfl
  obtain ⟨N, hN⟩ := TabCert2W.orbit_timedW Osc2TW (by decide) Osc2_edges (sound_total _ _ (fun _ _ => rfl)) (K := 17552) (by norm_num) Osc2_histUpTo Osc2G Osc2Psi Osc2_cplOK Osc2_cover
    25149944 Osc2_cmax (2 ^ (28 - 1)) (fun _ _ => NTree.fldZ_abs _ _ _ (by norm_num))
    (fun _ => by show |((0 : ℤ) : ℝ)| ≤ 2 ^ (28 - 1); norm_num) (fun _ _ => NTree.fldZ_abs _ _ _ (by norm_num))
    8 (fun _ _ => (NTree.fldZ_abs _ _ _ (by norm_num)).trans (by rw [hD]; norm_num))
    (fun _ => (NTree.fldZ_abs _ _ _ (by norm_num)).trans (by rw [hD]; norm_num)) ε hε
  refine ⟨N, fun n hn x T hT v => (hN n hn x T hT v).trans (le_of_eq ?_)⟩
  rw [hη, hD]; norm_num

/-- **The long-time average.**  For every `ε` there are `T₀` and `N`, the same for all configurations, such that the density averaged over
the first `T ≥ T₀` generations is at most `0.504732073 + ε` in every box of side `n ≥ N`. -/
theorem longtime_density_Osc2 :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ N : ℕ, ∀ T ≥ T₀, ∀ n ≥ N, ∀ (x : Config) (v : ℤ × ℤ),
      phaseAvgDensity x T v n ≤ 504732073 / 1000000000 + ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := orbit_density_Osc2 (ε / 2) (half_pos hε)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (33 / ε)
  refine ⟨T₀ + 1, N, fun T hT n hn x v => (hN n hn x T (by omega) v).trans ?_⟩
  have hT' : (T₀ : ℝ) < T := by exact_mod_cast (by omega : T₀ < T)
  have hTp : (0 : ℝ) < T := lt_of_le_of_lt (Nat.cast_nonneg _) hT'
  have h : (33 : ℝ) / (2 * T) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp (hT₀.trans hT')
    nlinarith
  norm_num at h ⊢
  linarith

end StripRegular

#print axioms StripRegular.longtime_density_Osc2
