import GolDensity.ShortPeriodSharp
import GolDensity.Symmetry
import GolDensity.Certs.CertTw4x1Data
import GolDensity.Certs.CertTw4x1Bnb0
import GolDensity.Certs.CertTw4x1Bnb1
import GolDensity.Certs.CertTw4x1Bnb2
import GolDensity.Certs.CertTw4x1Bnb3

/-!
# Oscillators with a period vector of squared length at most `17`

`oscillator_density_le_half_of_short_period` covers the translations with `|s|² ≤ 16`.  The next
vectors are `(±4, ±1)` and `(±1, ±4)`.  The twisted window of `search/twist.py` with `|d| ≤ 5`
(`22` cells, `659 729` admissible patterns) gives exactly `1/2` for `(4, 1)`, for every time period,
with the transfer split into five tables on six consecutive representatives
(`search/gcert_export.py twist 4 1 1/2 ... 5 6`), and the grid symmetries of
`GolDensity/Symmetry.lean` carry the bound to the other seven vectors.  The bound is attained:
vertical stripes are invariant under `(±4, ±1)`, horizontal stripes under `(±1, ±4)`
(`short_period_density_sup17`).
-/

open Finset

set_option maxRecDepth 100000

theorem certTw4x1_static : certTw4x1.checkStatic = true := by decide +kernel

theorem certTw4x1_bnb : bdfs certTw4x1.base.c certTw4x1.base.W.length 0 certTw4x1.mfactors = true := by
  show bdfs certTw4x1.base.c (16 + 6) 0 certTw4x1.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw4x1_p0, certTw4x1_p1, certTw4x1_p2, certTw4x1_p3, certTw4x1_p4, certTw4x1_p5, certTw4x1_p6, certTw4x1_p7, certTw4x1_p8, certTw4x1_p9, certTw4x1_p10, certTw4x1_p11, certTw4x1_p12, certTw4x1_p13, certTw4x1_p14, certTw4x1_p15, certTw4x1_p16, certTw4x1_p17, certTw4x1_p18, certTw4x1_p19, certTw4x1_p20, certTw4x1_p21, certTw4x1_p22, certTw4x1_p23, certTw4x1_p24, certTw4x1_p25, certTw4x1_p26, certTw4x1_p27, certTw4x1_p28, certTw4x1_p29, certTw4x1_p30, certTw4x1_p31, certTw4x1_p32, certTw4x1_p33, certTw4x1_p34, certTw4x1_p35, certTw4x1_p36, certTw4x1_p37, certTw4x1_p38, certTw4x1_p39, certTw4x1_p40, certTw4x1_p41, certTw4x1_p42, certTw4x1_p43, certTw4x1_p44, certTw4x1_p45, certTw4x1_p46, certTw4x1_p47, certTw4x1_p48, certTw4x1_p49, certTw4x1_p50, certTw4x1_p51, certTw4x1_p52, certTw4x1_p53, certTw4x1_p54, certTw4x1_p55, certTw4x1_p56, certTw4x1_p57, certTw4x1_p58, certTw4x1_p59, certTw4x1_p60, certTw4x1_p61, certTw4x1_p62, certTw4x1_p63]

theorem certTw4x1_sound : certTw4x1.Sound := certTw4x1.sound certTw4x1_static certTw4x1_bnb

theorem certTw4x1_valid : certTw4x1.base.validS certTw4x1.s = true := by
  have h := certTw4x1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw4x1_life : certTw4x1.base.cons.all (fun K => K.kind == .life) = true := by
  decide +kernel

/-- Oscillators invariant under the translation by `(4, 1)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_4x1 : DensBound (4, 1) (1 / 2) := by
  intro p hp x hx hsx
  have h := GCert.oscillator_density_le_periodic certTw4x1 certTw4x1_valid certTw4x1_sound rfl
    certTw4x1_life p hp x hx hsx
  have hc : (certTw4x1.base.c : ℝ) / certTw4x1.base.den = 1 / 2 := by
    norm_num [certTw4x1, certTw4x1Base]
  simpa only [hc] using h

/-- A bound for the translation `s` gives the same bound for the reflected translation. -/
theorem DensBound.flipY {s : ℤ × ℤ} {c : ℝ} (h : DensBound s c) : DensBound (_root_.flipY s) c := by
  intro p hp x hx hsx ε hε
  have hx' : life^[p] (x ∘ _root_.flipY) = x ∘ _root_.flipY := by
    rw [iterate_life_comp _ flipY_add offsetList_flipY, hx]
  obtain ⟨N, hN⟩ := h p hp _ hx' (comp_flipY_shift x s hsx) ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hv := hN n hn (v.1, -v.2 - n + 1)
  rwa [phaseAvgDensity_comp_flipY] at hv

/-- A bound for the translation `s` gives the same bound for the transposed translation. -/
theorem DensBound.swapXY {s : ℤ × ℤ} {c : ℝ} (h : DensBound s c) : DensBound (_root_.swapXY s) c := by
  intro p hp x hx hsx ε hε
  have hx' : life^[p] (x ∘ _root_.swapXY) = x ∘ _root_.swapXY := by
    rw [iterate_life_comp _ swapXY_add offsetList_swapXY, hx]
  obtain ⟨N, hN⟩ := h p hp _ hx' (comp_swapXY_shift x s hsx) ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hv := hN n hn (v.2, v.1)
  rwa [phaseAvgDensity_comp_swapXY] at hv

/-- **The conjecture for oscillators with a period vector of length at most `√17`.**  Every
oscillator invariant under a nonzero translation `s` with `s.1² + s.2² ≤ 17` has density at most
`1/2`. -/
theorem oscillator_density_le_half_of_short_period17 (s : ℤ × ℤ) (hs : s ≠ 0)
    (h17 : s.1 ^ 2 + s.2 ^ 2 ≤ 17) : DensBound s (1 / 2) := by
  rcases lt_or_eq_of_le h17 with hlt | heq
  · exact oscillator_density_le_half_of_short_period s hs (by omega)
  obtain ⟨a, b⟩ := s
  simp only at heq
  have ha : -4 ≤ a ∧ a ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 5), sq_nonneg (a - 5)]
  have hb : -4 ≤ b ∧ b ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b + 5), sq_nonneg (b - 5)]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have h1 : DensBound (4, 1) (1 / 2) := oscillator_density_le_of_period_4x1
  have h2 : DensBound (4, -1) (1 / 2) := by simpa [flipY] using h1.flipY
  have h3 : DensBound (1, 4) (1 / 2) := by simpa [swapXY] using h1.swapXY
  have h4 : DensBound (1, -4) (1 / 2) := by simpa [flipY, swapXY] using h1.flipY.swapXY.neg
  interval_cases a <;> interval_cases b <;>
    first
    | (norm_num at heq; done)
    | exact h1 | exact h2 | exact h3 | exact h4
    | exact h1.neg | exact h2.neg | exact h3.neg | exact h4.neg

/-- **The maximal density for period vectors of length at most `√17`.**  For every nonzero `s` with
`|s|² ≤ 17` other than `(±1, ±1)`, every oscillator invariant under `s` has density at most `1/2`,
and no smaller constant works. -/
theorem short_period_density_sup17 (s : ℤ × ℤ) (hs : s ≠ 0) (h17 : s.1 ^ 2 + s.2 ^ 2 ≤ 17)
    (hnd : ¬ (s.1 ^ 2 = 1 ∧ s.2 ^ 2 = 1)) :
    DensBound s (1 / 2) ∧ ∀ c : ℝ, c < 1 / 2 → ¬ DensBound s c := by
  refine ⟨oscillator_density_le_half_of_short_period17 s hs h17, fun c hc => ?_⟩
  rcases lt_or_eq_of_le h17 with hlt | heq
  · exact (short_period_density_sup s hs (by omega) hnd).2 c hc
  obtain ⟨a, b⟩ := s
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · exact not_densBound_of_still stripes _ life_stripes (stripes_shift a b ha) 2 (by norm_num)
      phaseAvgDensity_stripes c hc
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exact not_densBound_of_still hstripes _ life_hstripes (hstripes_shift a b hb) 2 (by norm_num)
      density_hstripes c hc
  simp only at heq
  have h : Even (a ^ 2 + b ^ 2) := (Int.odd_iff.mpr ha).pow.add_odd (Int.odd_iff.mpr hb).pow
  rw [heq, Int.even_iff] at h
  norm_num at h
