import GolDensity.General
import GolDensity.Certs.CertActData
import GolDensity.Certs.CertActBnb0
import GolDensity.Certs.CertActBnb1
import GolDensity.Certs.CertActBnb2
import GolDensity.Certs.CertActBnb3

/-!
# Density versus activity: excess density costs activity

The *activity* of an oscillator is the fraction of cell-steps at which a cell changes state
(`phaseAvgActivity`).  A certificate on the 3×3×2 window with the extra objective term
`-K [P(0 - e₃) ≠ P(0)]` (`search/gcert_export.py act`, checked by branch and bound through
`GolDensity/General.lean`) has `c / den = 1/2` and `K / den = 1/20`.  Hence every oscillator
satisfies `density ≤ 1/2 + activity / 20`.  Still lifes have activity `0`, so this contains the
still-life case of the conjecture; an oscillator of density `1/2 + δ` must change state at a
fraction at least `20 δ` of its cell-steps.
-/

set_option maxRecDepth 100000

theorem certAct_static : certAct.checkStatic = true := by decide +kernel

theorem certAct_bnb : bdfs certAct.base.c certAct.base.W.length 0 certAct.mfactors = true := by
  show bdfs certAct.base.c (12 + 6) 0 certAct.mfactors = true
  refine bdfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certAct_p0, certAct_p1, certAct_p2, certAct_p3, certAct_p4, certAct_p5, certAct_p6, certAct_p7, certAct_p8, certAct_p9, certAct_p10, certAct_p11, certAct_p12, certAct_p13, certAct_p14, certAct_p15, certAct_p16, certAct_p17, certAct_p18, certAct_p19, certAct_p20, certAct_p21, certAct_p22, certAct_p23, certAct_p24, certAct_p25, certAct_p26, certAct_p27, certAct_p28, certAct_p29, certAct_p30, certAct_p31, certAct_p32, certAct_p33, certAct_p34, certAct_p35, certAct_p36, certAct_p37, certAct_p38, certAct_p39, certAct_p40, certAct_p41, certAct_p42, certAct_p43, certAct_p44, certAct_p45, certAct_p46, certAct_p47, certAct_p48, certAct_p49, certAct_p50, certAct_p51, certAct_p52, certAct_p53, certAct_p54, certAct_p55, certAct_p56, certAct_p57, certAct_p58, certAct_p59, certAct_p60, certAct_p61, certAct_p62, certAct_p63]

theorem certAct_sound : certAct.Sound := certAct.sound certAct_static certAct_bnb

theorem certAct_valid : certAct.base.validS certAct.s = true := by
  have h := certAct_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certAct_life : certAct.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Density versus activity.**  Every oscillator satisfies
`density ≤ 1/2 + activity / 20` (up to `ε`, on large boxes). -/
theorem oscillator_density_le_half_add_activity (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + 1 / 20 * phaseAvgActivity x p v n + ε := by
  have h := GCert.oscillator_density_le_activity certAct certAct_valid certAct_sound rfl
    3000000 4 13 rfl (by decide) (by decide) certAct_life p hp x hx
  have hc : (certAct.base.c : ℝ) / certAct.base.den = 1 / 2 := by
    norm_num [certAct, certActBase]
  have hk : ((3000000 : ℕ) : ℝ) / certAct.base.den = 1 / 20 := by
    norm_num [certAct, certActBase]
  simpa only [hc, hk] using h
