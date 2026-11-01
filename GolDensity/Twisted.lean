import GolDensity.General
import GolDensity.PhaseCounterexample
import GolDensity.Certs.CertTw1x1Data
import GolDensity.Certs.CertTw1x1Bnb0
import GolDensity.Certs.CertTw1xm1Data
import GolDensity.Certs.CertTw1xm1Bnb0
import GolDensity.Certs.CertTw1x2Data
import GolDensity.Certs.CertTw1x2Bnb0
import GolDensity.Certs.CertTw1x2Bnb1
import GolDensity.Certs.CertTw1x2Bnb2
import GolDensity.Certs.CertTw1x2Bnb3
import GolDensity.Certs.CertTw2x1Data
import GolDensity.Certs.CertTw2x1Bnb0
import GolDensity.Certs.CertTw2x1Bnb1
import GolDensity.Certs.CertTw2x1Bnb2
import GolDensity.Certs.CertTw2x1Bnb3
import GolDensity.Certs.CertTw1xm2Data
import GolDensity.Certs.CertTw1xm2Bnb0
import GolDensity.Certs.CertTw1xm2Bnb1
import GolDensity.Certs.CertTw1xm2Bnb2
import GolDensity.Certs.CertTw1xm2Bnb3
import GolDensity.Certs.CertTw2xm1Data
import GolDensity.Certs.CertTw2xm1Bnb0
import GolDensity.Certs.CertTw2xm1Bnb1
import GolDensity.Certs.CertTw2xm1Bnb2
import GolDensity.Certs.CertTw2xm1Bnb3
import GolDensity.Certs.CertTw1x3Data
import GolDensity.Certs.CertTw1x3Bnb0
import GolDensity.Certs.CertTw1x3Bnb1
import GolDensity.Certs.CertTw1x3Bnb2
import GolDensity.Certs.CertTw1x3Bnb3
import GolDensity.Certs.CertTw3x1Data
import GolDensity.Certs.CertTw3x1Bnb0
import GolDensity.Certs.CertTw3x1Bnb1
import GolDensity.Certs.CertTw3x1Bnb2
import GolDensity.Certs.CertTw3x1Bnb3
import GolDensity.Certs.CertTw1xm3Data
import GolDensity.Certs.CertTw1xm3Bnb0
import GolDensity.Certs.CertTw1xm3Bnb1
import GolDensity.Certs.CertTw1xm3Bnb2
import GolDensity.Certs.CertTw1xm3Bnb3
import GolDensity.Certs.CertTw3xm1Data
import GolDensity.Certs.CertTw3xm1Bnb0
import GolDensity.Certs.CertTw3xm1Bnb1
import GolDensity.Certs.CertTw3xm1Bnb2
import GolDensity.Certs.CertTw3xm1Bnb3
import GolDensity.Certs.CertTw2x2Data
import GolDensity.Certs.CertTw2x2Bnb0
import GolDensity.Certs.CertTw2x2Bnb1
import GolDensity.Certs.CertTw2x2Bnb2
import GolDensity.Certs.CertTw2x2Bnb3
import GolDensity.Certs.CertTw2xm2Data
import GolDensity.Certs.CertTw2xm2Bnb0
import GolDensity.Certs.CertTw2xm2Bnb1
import GolDensity.Certs.CertTw2xm2Bnb2
import GolDensity.Certs.CertTw2xm2Bnb3
import GolDensity.Certs.CertTw2x3Data
import GolDensity.Certs.CertTw2x3Bnb0
import GolDensity.Certs.CertTw2x3Bnb1
import GolDensity.Certs.CertTw2x3Bnb2
import GolDensity.Certs.CertTw2x3Bnb3
import GolDensity.Certs.CertTw3x2Data
import GolDensity.Certs.CertTw3x2Bnb0
import GolDensity.Certs.CertTw3x2Bnb1
import GolDensity.Certs.CertTw3x2Bnb2
import GolDensity.Certs.CertTw3x2Bnb3
import GolDensity.Certs.CertTw2xm3Data
import GolDensity.Certs.CertTw2xm3Bnb0
import GolDensity.Certs.CertTw2xm3Bnb1
import GolDensity.Certs.CertTw2xm3Bnb2
import GolDensity.Certs.CertTw2xm3Bnb3
import GolDensity.Certs.CertTw3xm2Data
import GolDensity.Certs.CertTw3xm2Bnb0
import GolDensity.Certs.CertTw3xm2Bnb1
import GolDensity.Certs.CertTw3xm2Bnb2
import GolDensity.Certs.CertTw3xm2Bnb3

/-!
# Oscillators invariant under a twisted translation

For a translation `s = (a, b)` with `b ≠ 0`, the classes of `ℤ² / ⟨s⟩` are represented by cells
`d e + m s'` (`search/twist.py`), and a window of two generations of representatives wraps around
the quotient: every neighbour of a representative differs from the representative of its class by
a multiple of `s` (accepted by `perEq`).  Certificates of 14–22 cells give exactly `1/2` for
`(1, ±2)`, `(2, ±1)`, `(1, ±3)`, `(3, ±1)`, `(2, ±2)`, `(2, ±3)` and `(3, ±2)`, and exactly `3/8` for
the diagonal translations `(1, ±1)`, where `3/8` is attained.
-/

open Finset

set_option maxRecDepth 100000

theorem certTw1x1_static : certTw1x1.checkStatic = true := by decide +kernel

theorem certTw1x1_bnb : bdfs certTw1x1.base.c certTw1x1.base.W.length 0 certTw1x1.mfactors = true := by
  show bdfs certTw1x1.base.c (8 + 6) 0 certTw1x1.mfactors = true
  refine bdfs_of_prefixes _ 8 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw1x1_p0, certTw1x1_p1, certTw1x1_p2, certTw1x1_p3, certTw1x1_p4, certTw1x1_p5, certTw1x1_p6, certTw1x1_p7, certTw1x1_p8, certTw1x1_p9, certTw1x1_p10, certTw1x1_p11, certTw1x1_p12, certTw1x1_p13, certTw1x1_p14, certTw1x1_p15, certTw1x1_p16, certTw1x1_p17, certTw1x1_p18, certTw1x1_p19, certTw1x1_p20, certTw1x1_p21, certTw1x1_p22, certTw1x1_p23, certTw1x1_p24, certTw1x1_p25, certTw1x1_p26, certTw1x1_p27, certTw1x1_p28, certTw1x1_p29, certTw1x1_p30, certTw1x1_p31, certTw1x1_p32, certTw1x1_p33, certTw1x1_p34, certTw1x1_p35, certTw1x1_p36, certTw1x1_p37, certTw1x1_p38, certTw1x1_p39, certTw1x1_p40, certTw1x1_p41, certTw1x1_p42, certTw1x1_p43, certTw1x1_p44, certTw1x1_p45, certTw1x1_p46, certTw1x1_p47, certTw1x1_p48, certTw1x1_p49, certTw1x1_p50, certTw1x1_p51, certTw1x1_p52, certTw1x1_p53, certTw1x1_p54, certTw1x1_p55, certTw1x1_p56, certTw1x1_p57, certTw1x1_p58, certTw1x1_p59, certTw1x1_p60, certTw1x1_p61, certTw1x1_p62, certTw1x1_p63]

theorem certTw1x1_sound : certTw1x1.Sound := certTw1x1.sound certTw1x1_static certTw1x1_bnb

theorem certTw1x1_valid : certTw1x1.base.validS certTw1x1.s = true := by
  have h := certTw1x1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw1x1_life : certTw1x1.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(1, 1)` have density at most `3/8`. -/
theorem oscillator_density_le_of_period_1x1 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (1, 1)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 3 / 8 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw1x1 certTw1x1_valid certTw1x1_sound rfl certTw1x1_life
    p hp x hx hsx
  have hc : (certTw1x1.base.c : ℝ) / certTw1x1.base.den = 3 / 8 := by
    norm_num [certTw1x1, certTw1x1Base]
  simpa only [hc] using h

theorem certTw1xm1_static : certTw1xm1.checkStatic = true := by decide +kernel

theorem certTw1xm1_bnb : bdfs certTw1xm1.base.c certTw1xm1.base.W.length 0 certTw1xm1.mfactors = true := by
  show bdfs certTw1xm1.base.c (8 + 6) 0 certTw1xm1.mfactors = true
  refine bdfs_of_prefixes _ 8 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw1xm1_p0, certTw1xm1_p1, certTw1xm1_p2, certTw1xm1_p3, certTw1xm1_p4, certTw1xm1_p5, certTw1xm1_p6, certTw1xm1_p7, certTw1xm1_p8, certTw1xm1_p9, certTw1xm1_p10, certTw1xm1_p11, certTw1xm1_p12, certTw1xm1_p13, certTw1xm1_p14, certTw1xm1_p15, certTw1xm1_p16, certTw1xm1_p17, certTw1xm1_p18, certTw1xm1_p19, certTw1xm1_p20, certTw1xm1_p21, certTw1xm1_p22, certTw1xm1_p23, certTw1xm1_p24, certTw1xm1_p25, certTw1xm1_p26, certTw1xm1_p27, certTw1xm1_p28, certTw1xm1_p29, certTw1xm1_p30, certTw1xm1_p31, certTw1xm1_p32, certTw1xm1_p33, certTw1xm1_p34, certTw1xm1_p35, certTw1xm1_p36, certTw1xm1_p37, certTw1xm1_p38, certTw1xm1_p39, certTw1xm1_p40, certTw1xm1_p41, certTw1xm1_p42, certTw1xm1_p43, certTw1xm1_p44, certTw1xm1_p45, certTw1xm1_p46, certTw1xm1_p47, certTw1xm1_p48, certTw1xm1_p49, certTw1xm1_p50, certTw1xm1_p51, certTw1xm1_p52, certTw1xm1_p53, certTw1xm1_p54, certTw1xm1_p55, certTw1xm1_p56, certTw1xm1_p57, certTw1xm1_p58, certTw1xm1_p59, certTw1xm1_p60, certTw1xm1_p61, certTw1xm1_p62, certTw1xm1_p63]

theorem certTw1xm1_sound : certTw1xm1.Sound := certTw1xm1.sound certTw1xm1_static certTw1xm1_bnb

theorem certTw1xm1_valid : certTw1xm1.base.validS certTw1xm1.s = true := by
  have h := certTw1xm1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw1xm1_life : certTw1xm1.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(1, -1)` have density at most `3/8`. -/
theorem oscillator_density_le_of_period_1xm1 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (1, -1)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 3 / 8 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw1xm1 certTw1xm1_valid certTw1xm1_sound rfl certTw1xm1_life
    p hp x hx hsx
  have hc : (certTw1xm1.base.c : ℝ) / certTw1xm1.base.den = 3 / 8 := by
    norm_num [certTw1xm1, certTw1xm1Base]
  simpa only [hc] using h

theorem certTw1x2_static : certTw1x2.checkStatic = true := by decide +kernel

theorem certTw1x2_bnb : bdfs certTw1x2.base.c certTw1x2.base.W.length 0 certTw1x2.mfactors = true := by
  show bdfs certTw1x2.base.c (12 + 6) 0 certTw1x2.mfactors = true
  refine bdfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw1x2_p0, certTw1x2_p1, certTw1x2_p2, certTw1x2_p3, certTw1x2_p4, certTw1x2_p5, certTw1x2_p6, certTw1x2_p7, certTw1x2_p8, certTw1x2_p9, certTw1x2_p10, certTw1x2_p11, certTw1x2_p12, certTw1x2_p13, certTw1x2_p14, certTw1x2_p15, certTw1x2_p16, certTw1x2_p17, certTw1x2_p18, certTw1x2_p19, certTw1x2_p20, certTw1x2_p21, certTw1x2_p22, certTw1x2_p23, certTw1x2_p24, certTw1x2_p25, certTw1x2_p26, certTw1x2_p27, certTw1x2_p28, certTw1x2_p29, certTw1x2_p30, certTw1x2_p31, certTw1x2_p32, certTw1x2_p33, certTw1x2_p34, certTw1x2_p35, certTw1x2_p36, certTw1x2_p37, certTw1x2_p38, certTw1x2_p39, certTw1x2_p40, certTw1x2_p41, certTw1x2_p42, certTw1x2_p43, certTw1x2_p44, certTw1x2_p45, certTw1x2_p46, certTw1x2_p47, certTw1x2_p48, certTw1x2_p49, certTw1x2_p50, certTw1x2_p51, certTw1x2_p52, certTw1x2_p53, certTw1x2_p54, certTw1x2_p55, certTw1x2_p56, certTw1x2_p57, certTw1x2_p58, certTw1x2_p59, certTw1x2_p60, certTw1x2_p61, certTw1x2_p62, certTw1x2_p63]

theorem certTw1x2_sound : certTw1x2.Sound := certTw1x2.sound certTw1x2_static certTw1x2_bnb

theorem certTw1x2_valid : certTw1x2.base.validS certTw1x2.s = true := by
  have h := certTw1x2_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw1x2_life : certTw1x2.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(1, 2)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_1x2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (1, 2)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw1x2 certTw1x2_valid certTw1x2_sound rfl certTw1x2_life
    p hp x hx hsx
  have hc : (certTw1x2.base.c : ℝ) / certTw1x2.base.den = 1 / 2 := by
    norm_num [certTw1x2, certTw1x2Base]
  simpa only [hc] using h

theorem certTw2x1_static : certTw2x1.checkStatic = true := by decide +kernel

theorem certTw2x1_bnb : bdfs certTw2x1.base.c certTw2x1.base.W.length 0 certTw2x1.mfactors = true := by
  show bdfs certTw2x1.base.c (12 + 6) 0 certTw2x1.mfactors = true
  refine bdfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw2x1_p0, certTw2x1_p1, certTw2x1_p2, certTw2x1_p3, certTw2x1_p4, certTw2x1_p5, certTw2x1_p6, certTw2x1_p7, certTw2x1_p8, certTw2x1_p9, certTw2x1_p10, certTw2x1_p11, certTw2x1_p12, certTw2x1_p13, certTw2x1_p14, certTw2x1_p15, certTw2x1_p16, certTw2x1_p17, certTw2x1_p18, certTw2x1_p19, certTw2x1_p20, certTw2x1_p21, certTw2x1_p22, certTw2x1_p23, certTw2x1_p24, certTw2x1_p25, certTw2x1_p26, certTw2x1_p27, certTw2x1_p28, certTw2x1_p29, certTw2x1_p30, certTw2x1_p31, certTw2x1_p32, certTw2x1_p33, certTw2x1_p34, certTw2x1_p35, certTw2x1_p36, certTw2x1_p37, certTw2x1_p38, certTw2x1_p39, certTw2x1_p40, certTw2x1_p41, certTw2x1_p42, certTw2x1_p43, certTw2x1_p44, certTw2x1_p45, certTw2x1_p46, certTw2x1_p47, certTw2x1_p48, certTw2x1_p49, certTw2x1_p50, certTw2x1_p51, certTw2x1_p52, certTw2x1_p53, certTw2x1_p54, certTw2x1_p55, certTw2x1_p56, certTw2x1_p57, certTw2x1_p58, certTw2x1_p59, certTw2x1_p60, certTw2x1_p61, certTw2x1_p62, certTw2x1_p63]

theorem certTw2x1_sound : certTw2x1.Sound := certTw2x1.sound certTw2x1_static certTw2x1_bnb

theorem certTw2x1_valid : certTw2x1.base.validS certTw2x1.s = true := by
  have h := certTw2x1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw2x1_life : certTw2x1.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(2, 1)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_2x1 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (2, 1)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw2x1 certTw2x1_valid certTw2x1_sound rfl certTw2x1_life
    p hp x hx hsx
  have hc : (certTw2x1.base.c : ℝ) / certTw2x1.base.den = 1 / 2 := by
    norm_num [certTw2x1, certTw2x1Base]
  simpa only [hc] using h

theorem certTw1xm2_static : certTw1xm2.checkStatic = true := by decide +kernel

theorem certTw1xm2_bnb : bdfs certTw1xm2.base.c certTw1xm2.base.W.length 0 certTw1xm2.mfactors = true := by
  show bdfs certTw1xm2.base.c (12 + 6) 0 certTw1xm2.mfactors = true
  refine bdfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw1xm2_p0, certTw1xm2_p1, certTw1xm2_p2, certTw1xm2_p3, certTw1xm2_p4, certTw1xm2_p5, certTw1xm2_p6, certTw1xm2_p7, certTw1xm2_p8, certTw1xm2_p9, certTw1xm2_p10, certTw1xm2_p11, certTw1xm2_p12, certTw1xm2_p13, certTw1xm2_p14, certTw1xm2_p15, certTw1xm2_p16, certTw1xm2_p17, certTw1xm2_p18, certTw1xm2_p19, certTw1xm2_p20, certTw1xm2_p21, certTw1xm2_p22, certTw1xm2_p23, certTw1xm2_p24, certTw1xm2_p25, certTw1xm2_p26, certTw1xm2_p27, certTw1xm2_p28, certTw1xm2_p29, certTw1xm2_p30, certTw1xm2_p31, certTw1xm2_p32, certTw1xm2_p33, certTw1xm2_p34, certTw1xm2_p35, certTw1xm2_p36, certTw1xm2_p37, certTw1xm2_p38, certTw1xm2_p39, certTw1xm2_p40, certTw1xm2_p41, certTw1xm2_p42, certTw1xm2_p43, certTw1xm2_p44, certTw1xm2_p45, certTw1xm2_p46, certTw1xm2_p47, certTw1xm2_p48, certTw1xm2_p49, certTw1xm2_p50, certTw1xm2_p51, certTw1xm2_p52, certTw1xm2_p53, certTw1xm2_p54, certTw1xm2_p55, certTw1xm2_p56, certTw1xm2_p57, certTw1xm2_p58, certTw1xm2_p59, certTw1xm2_p60, certTw1xm2_p61, certTw1xm2_p62, certTw1xm2_p63]

theorem certTw1xm2_sound : certTw1xm2.Sound := certTw1xm2.sound certTw1xm2_static certTw1xm2_bnb

theorem certTw1xm2_valid : certTw1xm2.base.validS certTw1xm2.s = true := by
  have h := certTw1xm2_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw1xm2_life : certTw1xm2.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(1, -2)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_1xm2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (1, -2)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw1xm2 certTw1xm2_valid certTw1xm2_sound rfl certTw1xm2_life
    p hp x hx hsx
  have hc : (certTw1xm2.base.c : ℝ) / certTw1xm2.base.den = 1 / 2 := by
    norm_num [certTw1xm2, certTw1xm2Base]
  simpa only [hc] using h

theorem certTw2xm1_static : certTw2xm1.checkStatic = true := by decide +kernel

theorem certTw2xm1_bnb : bdfs certTw2xm1.base.c certTw2xm1.base.W.length 0 certTw2xm1.mfactors = true := by
  show bdfs certTw2xm1.base.c (12 + 6) 0 certTw2xm1.mfactors = true
  refine bdfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw2xm1_p0, certTw2xm1_p1, certTw2xm1_p2, certTw2xm1_p3, certTw2xm1_p4, certTw2xm1_p5, certTw2xm1_p6, certTw2xm1_p7, certTw2xm1_p8, certTw2xm1_p9, certTw2xm1_p10, certTw2xm1_p11, certTw2xm1_p12, certTw2xm1_p13, certTw2xm1_p14, certTw2xm1_p15, certTw2xm1_p16, certTw2xm1_p17, certTw2xm1_p18, certTw2xm1_p19, certTw2xm1_p20, certTw2xm1_p21, certTw2xm1_p22, certTw2xm1_p23, certTw2xm1_p24, certTw2xm1_p25, certTw2xm1_p26, certTw2xm1_p27, certTw2xm1_p28, certTw2xm1_p29, certTw2xm1_p30, certTw2xm1_p31, certTw2xm1_p32, certTw2xm1_p33, certTw2xm1_p34, certTw2xm1_p35, certTw2xm1_p36, certTw2xm1_p37, certTw2xm1_p38, certTw2xm1_p39, certTw2xm1_p40, certTw2xm1_p41, certTw2xm1_p42, certTw2xm1_p43, certTw2xm1_p44, certTw2xm1_p45, certTw2xm1_p46, certTw2xm1_p47, certTw2xm1_p48, certTw2xm1_p49, certTw2xm1_p50, certTw2xm1_p51, certTw2xm1_p52, certTw2xm1_p53, certTw2xm1_p54, certTw2xm1_p55, certTw2xm1_p56, certTw2xm1_p57, certTw2xm1_p58, certTw2xm1_p59, certTw2xm1_p60, certTw2xm1_p61, certTw2xm1_p62, certTw2xm1_p63]

theorem certTw2xm1_sound : certTw2xm1.Sound := certTw2xm1.sound certTw2xm1_static certTw2xm1_bnb

theorem certTw2xm1_valid : certTw2xm1.base.validS certTw2xm1.s = true := by
  have h := certTw2xm1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw2xm1_life : certTw2xm1.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(2, -1)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_2xm1 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (2, -1)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw2xm1 certTw2xm1_valid certTw2xm1_sound rfl certTw2xm1_life
    p hp x hx hsx
  have hc : (certTw2xm1.base.c : ℝ) / certTw2xm1.base.den = 1 / 2 := by
    norm_num [certTw2xm1, certTw2xm1Base]
  simpa only [hc] using h

theorem certTw1x3_static : certTw1x3.checkStatic = true := by decide +kernel

theorem certTw1x3_bnb : bdfs certTw1x3.base.c certTw1x3.base.W.length 0 certTw1x3.mfactors = true := by
  show bdfs certTw1x3.base.c (16 + 6) 0 certTw1x3.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw1x3_p0, certTw1x3_p1, certTw1x3_p2, certTw1x3_p3, certTw1x3_p4, certTw1x3_p5, certTw1x3_p6, certTw1x3_p7, certTw1x3_p8, certTw1x3_p9, certTw1x3_p10, certTw1x3_p11, certTw1x3_p12, certTw1x3_p13, certTw1x3_p14, certTw1x3_p15, certTw1x3_p16, certTw1x3_p17, certTw1x3_p18, certTw1x3_p19, certTw1x3_p20, certTw1x3_p21, certTw1x3_p22, certTw1x3_p23, certTw1x3_p24, certTw1x3_p25, certTw1x3_p26, certTw1x3_p27, certTw1x3_p28, certTw1x3_p29, certTw1x3_p30, certTw1x3_p31, certTw1x3_p32, certTw1x3_p33, certTw1x3_p34, certTw1x3_p35, certTw1x3_p36, certTw1x3_p37, certTw1x3_p38, certTw1x3_p39, certTw1x3_p40, certTw1x3_p41, certTw1x3_p42, certTw1x3_p43, certTw1x3_p44, certTw1x3_p45, certTw1x3_p46, certTw1x3_p47, certTw1x3_p48, certTw1x3_p49, certTw1x3_p50, certTw1x3_p51, certTw1x3_p52, certTw1x3_p53, certTw1x3_p54, certTw1x3_p55, certTw1x3_p56, certTw1x3_p57, certTw1x3_p58, certTw1x3_p59, certTw1x3_p60, certTw1x3_p61, certTw1x3_p62, certTw1x3_p63]

theorem certTw1x3_sound : certTw1x3.Sound := certTw1x3.sound certTw1x3_static certTw1x3_bnb

theorem certTw1x3_valid : certTw1x3.base.validS certTw1x3.s = true := by
  have h := certTw1x3_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw1x3_life : certTw1x3.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(1, 3)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_1x3 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (1, 3)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw1x3 certTw1x3_valid certTw1x3_sound rfl certTw1x3_life
    p hp x hx hsx
  have hc : (certTw1x3.base.c : ℝ) / certTw1x3.base.den = 1 / 2 := by
    norm_num [certTw1x3, certTw1x3Base]
  simpa only [hc] using h

theorem certTw3x1_static : certTw3x1.checkStatic = true := by decide +kernel

theorem certTw3x1_bnb : bdfs certTw3x1.base.c certTw3x1.base.W.length 0 certTw3x1.mfactors = true := by
  show bdfs certTw3x1.base.c (16 + 6) 0 certTw3x1.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw3x1_p0, certTw3x1_p1, certTw3x1_p2, certTw3x1_p3, certTw3x1_p4, certTw3x1_p5, certTw3x1_p6, certTw3x1_p7, certTw3x1_p8, certTw3x1_p9, certTw3x1_p10, certTw3x1_p11, certTw3x1_p12, certTw3x1_p13, certTw3x1_p14, certTw3x1_p15, certTw3x1_p16, certTw3x1_p17, certTw3x1_p18, certTw3x1_p19, certTw3x1_p20, certTw3x1_p21, certTw3x1_p22, certTw3x1_p23, certTw3x1_p24, certTw3x1_p25, certTw3x1_p26, certTw3x1_p27, certTw3x1_p28, certTw3x1_p29, certTw3x1_p30, certTw3x1_p31, certTw3x1_p32, certTw3x1_p33, certTw3x1_p34, certTw3x1_p35, certTw3x1_p36, certTw3x1_p37, certTw3x1_p38, certTw3x1_p39, certTw3x1_p40, certTw3x1_p41, certTw3x1_p42, certTw3x1_p43, certTw3x1_p44, certTw3x1_p45, certTw3x1_p46, certTw3x1_p47, certTw3x1_p48, certTw3x1_p49, certTw3x1_p50, certTw3x1_p51, certTw3x1_p52, certTw3x1_p53, certTw3x1_p54, certTw3x1_p55, certTw3x1_p56, certTw3x1_p57, certTw3x1_p58, certTw3x1_p59, certTw3x1_p60, certTw3x1_p61, certTw3x1_p62, certTw3x1_p63]

theorem certTw3x1_sound : certTw3x1.Sound := certTw3x1.sound certTw3x1_static certTw3x1_bnb

theorem certTw3x1_valid : certTw3x1.base.validS certTw3x1.s = true := by
  have h := certTw3x1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw3x1_life : certTw3x1.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(3, 1)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_3x1 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (3, 1)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw3x1 certTw3x1_valid certTw3x1_sound rfl certTw3x1_life
    p hp x hx hsx
  have hc : (certTw3x1.base.c : ℝ) / certTw3x1.base.den = 1 / 2 := by
    norm_num [certTw3x1, certTw3x1Base]
  simpa only [hc] using h

theorem certTw1xm3_static : certTw1xm3.checkStatic = true := by decide +kernel

theorem certTw1xm3_bnb : bdfs certTw1xm3.base.c certTw1xm3.base.W.length 0 certTw1xm3.mfactors = true := by
  show bdfs certTw1xm3.base.c (16 + 6) 0 certTw1xm3.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw1xm3_p0, certTw1xm3_p1, certTw1xm3_p2, certTw1xm3_p3, certTw1xm3_p4, certTw1xm3_p5, certTw1xm3_p6, certTw1xm3_p7, certTw1xm3_p8, certTw1xm3_p9, certTw1xm3_p10, certTw1xm3_p11, certTw1xm3_p12, certTw1xm3_p13, certTw1xm3_p14, certTw1xm3_p15, certTw1xm3_p16, certTw1xm3_p17, certTw1xm3_p18, certTw1xm3_p19, certTw1xm3_p20, certTw1xm3_p21, certTw1xm3_p22, certTw1xm3_p23, certTw1xm3_p24, certTw1xm3_p25, certTw1xm3_p26, certTw1xm3_p27, certTw1xm3_p28, certTw1xm3_p29, certTw1xm3_p30, certTw1xm3_p31, certTw1xm3_p32, certTw1xm3_p33, certTw1xm3_p34, certTw1xm3_p35, certTw1xm3_p36, certTw1xm3_p37, certTw1xm3_p38, certTw1xm3_p39, certTw1xm3_p40, certTw1xm3_p41, certTw1xm3_p42, certTw1xm3_p43, certTw1xm3_p44, certTw1xm3_p45, certTw1xm3_p46, certTw1xm3_p47, certTw1xm3_p48, certTw1xm3_p49, certTw1xm3_p50, certTw1xm3_p51, certTw1xm3_p52, certTw1xm3_p53, certTw1xm3_p54, certTw1xm3_p55, certTw1xm3_p56, certTw1xm3_p57, certTw1xm3_p58, certTw1xm3_p59, certTw1xm3_p60, certTw1xm3_p61, certTw1xm3_p62, certTw1xm3_p63]

theorem certTw1xm3_sound : certTw1xm3.Sound := certTw1xm3.sound certTw1xm3_static certTw1xm3_bnb

theorem certTw1xm3_valid : certTw1xm3.base.validS certTw1xm3.s = true := by
  have h := certTw1xm3_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw1xm3_life : certTw1xm3.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(1, -3)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_1xm3 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (1, -3)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw1xm3 certTw1xm3_valid certTw1xm3_sound rfl certTw1xm3_life
    p hp x hx hsx
  have hc : (certTw1xm3.base.c : ℝ) / certTw1xm3.base.den = 1 / 2 := by
    norm_num [certTw1xm3, certTw1xm3Base]
  simpa only [hc] using h

theorem certTw3xm1_static : certTw3xm1.checkStatic = true := by decide +kernel

theorem certTw3xm1_bnb : bdfs certTw3xm1.base.c certTw3xm1.base.W.length 0 certTw3xm1.mfactors = true := by
  show bdfs certTw3xm1.base.c (16 + 6) 0 certTw3xm1.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw3xm1_p0, certTw3xm1_p1, certTw3xm1_p2, certTw3xm1_p3, certTw3xm1_p4, certTw3xm1_p5, certTw3xm1_p6, certTw3xm1_p7, certTw3xm1_p8, certTw3xm1_p9, certTw3xm1_p10, certTw3xm1_p11, certTw3xm1_p12, certTw3xm1_p13, certTw3xm1_p14, certTw3xm1_p15, certTw3xm1_p16, certTw3xm1_p17, certTw3xm1_p18, certTw3xm1_p19, certTw3xm1_p20, certTw3xm1_p21, certTw3xm1_p22, certTw3xm1_p23, certTw3xm1_p24, certTw3xm1_p25, certTw3xm1_p26, certTw3xm1_p27, certTw3xm1_p28, certTw3xm1_p29, certTw3xm1_p30, certTw3xm1_p31, certTw3xm1_p32, certTw3xm1_p33, certTw3xm1_p34, certTw3xm1_p35, certTw3xm1_p36, certTw3xm1_p37, certTw3xm1_p38, certTw3xm1_p39, certTw3xm1_p40, certTw3xm1_p41, certTw3xm1_p42, certTw3xm1_p43, certTw3xm1_p44, certTw3xm1_p45, certTw3xm1_p46, certTw3xm1_p47, certTw3xm1_p48, certTw3xm1_p49, certTw3xm1_p50, certTw3xm1_p51, certTw3xm1_p52, certTw3xm1_p53, certTw3xm1_p54, certTw3xm1_p55, certTw3xm1_p56, certTw3xm1_p57, certTw3xm1_p58, certTw3xm1_p59, certTw3xm1_p60, certTw3xm1_p61, certTw3xm1_p62, certTw3xm1_p63]

theorem certTw3xm1_sound : certTw3xm1.Sound := certTw3xm1.sound certTw3xm1_static certTw3xm1_bnb

theorem certTw3xm1_valid : certTw3xm1.base.validS certTw3xm1.s = true := by
  have h := certTw3xm1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw3xm1_life : certTw3xm1.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(3, -1)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_3xm1 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (3, -1)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw3xm1 certTw3xm1_valid certTw3xm1_sound rfl certTw3xm1_life
    p hp x hx hsx
  have hc : (certTw3xm1.base.c : ℝ) / certTw3xm1.base.den = 1 / 2 := by
    norm_num [certTw3xm1, certTw3xm1Base]
  simpa only [hc] using h

theorem certTw2x2_static : certTw2x2.checkStatic = true := by decide +kernel

theorem certTw2x2_bnb : bdfs certTw2x2.base.c certTw2x2.base.W.length 0 certTw2x2.mfactors = true := by
  show bdfs certTw2x2.base.c (14 + 6) 0 certTw2x2.mfactors = true
  refine bdfs_of_prefixes _ 14 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw2x2_p0, certTw2x2_p1, certTw2x2_p2, certTw2x2_p3, certTw2x2_p4, certTw2x2_p5, certTw2x2_p6, certTw2x2_p7, certTw2x2_p8, certTw2x2_p9, certTw2x2_p10, certTw2x2_p11, certTw2x2_p12, certTw2x2_p13, certTw2x2_p14, certTw2x2_p15, certTw2x2_p16, certTw2x2_p17, certTw2x2_p18, certTw2x2_p19, certTw2x2_p20, certTw2x2_p21, certTw2x2_p22, certTw2x2_p23, certTw2x2_p24, certTw2x2_p25, certTw2x2_p26, certTw2x2_p27, certTw2x2_p28, certTw2x2_p29, certTw2x2_p30, certTw2x2_p31, certTw2x2_p32, certTw2x2_p33, certTw2x2_p34, certTw2x2_p35, certTw2x2_p36, certTw2x2_p37, certTw2x2_p38, certTw2x2_p39, certTw2x2_p40, certTw2x2_p41, certTw2x2_p42, certTw2x2_p43, certTw2x2_p44, certTw2x2_p45, certTw2x2_p46, certTw2x2_p47, certTw2x2_p48, certTw2x2_p49, certTw2x2_p50, certTw2x2_p51, certTw2x2_p52, certTw2x2_p53, certTw2x2_p54, certTw2x2_p55, certTw2x2_p56, certTw2x2_p57, certTw2x2_p58, certTw2x2_p59, certTw2x2_p60, certTw2x2_p61, certTw2x2_p62, certTw2x2_p63]

theorem certTw2x2_sound : certTw2x2.Sound := certTw2x2.sound certTw2x2_static certTw2x2_bnb

theorem certTw2x2_valid : certTw2x2.base.validS certTw2x2.s = true := by
  have h := certTw2x2_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw2x2_life : certTw2x2.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(2, 2)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_2x2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (2, 2)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw2x2 certTw2x2_valid certTw2x2_sound rfl certTw2x2_life
    p hp x hx hsx
  have hc : (certTw2x2.base.c : ℝ) / certTw2x2.base.den = 1 / 2 := by
    norm_num [certTw2x2, certTw2x2Base]
  simpa only [hc] using h

theorem certTw2xm2_static : certTw2xm2.checkStatic = true := by decide +kernel

theorem certTw2xm2_bnb : bdfs certTw2xm2.base.c certTw2xm2.base.W.length 0 certTw2xm2.mfactors = true := by
  show bdfs certTw2xm2.base.c (14 + 6) 0 certTw2xm2.mfactors = true
  refine bdfs_of_prefixes _ 14 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw2xm2_p0, certTw2xm2_p1, certTw2xm2_p2, certTw2xm2_p3, certTw2xm2_p4, certTw2xm2_p5, certTw2xm2_p6, certTw2xm2_p7, certTw2xm2_p8, certTw2xm2_p9, certTw2xm2_p10, certTw2xm2_p11, certTw2xm2_p12, certTw2xm2_p13, certTw2xm2_p14, certTw2xm2_p15, certTw2xm2_p16, certTw2xm2_p17, certTw2xm2_p18, certTw2xm2_p19, certTw2xm2_p20, certTw2xm2_p21, certTw2xm2_p22, certTw2xm2_p23, certTw2xm2_p24, certTw2xm2_p25, certTw2xm2_p26, certTw2xm2_p27, certTw2xm2_p28, certTw2xm2_p29, certTw2xm2_p30, certTw2xm2_p31, certTw2xm2_p32, certTw2xm2_p33, certTw2xm2_p34, certTw2xm2_p35, certTw2xm2_p36, certTw2xm2_p37, certTw2xm2_p38, certTw2xm2_p39, certTw2xm2_p40, certTw2xm2_p41, certTw2xm2_p42, certTw2xm2_p43, certTw2xm2_p44, certTw2xm2_p45, certTw2xm2_p46, certTw2xm2_p47, certTw2xm2_p48, certTw2xm2_p49, certTw2xm2_p50, certTw2xm2_p51, certTw2xm2_p52, certTw2xm2_p53, certTw2xm2_p54, certTw2xm2_p55, certTw2xm2_p56, certTw2xm2_p57, certTw2xm2_p58, certTw2xm2_p59, certTw2xm2_p60, certTw2xm2_p61, certTw2xm2_p62, certTw2xm2_p63]

theorem certTw2xm2_sound : certTw2xm2.Sound := certTw2xm2.sound certTw2xm2_static certTw2xm2_bnb

theorem certTw2xm2_valid : certTw2xm2.base.validS certTw2xm2.s = true := by
  have h := certTw2xm2_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw2xm2_life : certTw2xm2.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(2, -2)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_2xm2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (2, -2)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw2xm2 certTw2xm2_valid certTw2xm2_sound rfl certTw2xm2_life
    p hp x hx hsx
  have hc : (certTw2xm2.base.c : ℝ) / certTw2xm2.base.den = 1 / 2 := by
    norm_num [certTw2xm2, certTw2xm2Base]
  simpa only [hc] using h

theorem certTw2x3_static : certTw2x3.checkStatic = true := by decide +kernel

theorem certTw2x3_bnb : bdfs certTw2x3.base.c certTw2x3.base.W.length 0 certTw2x3.mfactors = true := by
  show bdfs certTw2x3.base.c (16 + 6) 0 certTw2x3.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw2x3_p0, certTw2x3_p1, certTw2x3_p2, certTw2x3_p3, certTw2x3_p4, certTw2x3_p5, certTw2x3_p6, certTw2x3_p7, certTw2x3_p8, certTw2x3_p9, certTw2x3_p10, certTw2x3_p11, certTw2x3_p12, certTw2x3_p13, certTw2x3_p14, certTw2x3_p15, certTw2x3_p16, certTw2x3_p17, certTw2x3_p18, certTw2x3_p19, certTw2x3_p20, certTw2x3_p21, certTw2x3_p22, certTw2x3_p23, certTw2x3_p24, certTw2x3_p25, certTw2x3_p26, certTw2x3_p27, certTw2x3_p28, certTw2x3_p29, certTw2x3_p30, certTw2x3_p31, certTw2x3_p32, certTw2x3_p33, certTw2x3_p34, certTw2x3_p35, certTw2x3_p36, certTw2x3_p37, certTw2x3_p38, certTw2x3_p39, certTw2x3_p40, certTw2x3_p41, certTw2x3_p42, certTw2x3_p43, certTw2x3_p44, certTw2x3_p45, certTw2x3_p46, certTw2x3_p47, certTw2x3_p48, certTw2x3_p49, certTw2x3_p50, certTw2x3_p51, certTw2x3_p52, certTw2x3_p53, certTw2x3_p54, certTw2x3_p55, certTw2x3_p56, certTw2x3_p57, certTw2x3_p58, certTw2x3_p59, certTw2x3_p60, certTw2x3_p61, certTw2x3_p62, certTw2x3_p63]

theorem certTw2x3_sound : certTw2x3.Sound := certTw2x3.sound certTw2x3_static certTw2x3_bnb

theorem certTw2x3_valid : certTw2x3.base.validS certTw2x3.s = true := by
  have h := certTw2x3_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw2x3_life : certTw2x3.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(2, 3)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_2x3 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (2, 3)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw2x3 certTw2x3_valid certTw2x3_sound rfl certTw2x3_life
    p hp x hx hsx
  have hc : (certTw2x3.base.c : ℝ) / certTw2x3.base.den = 1 / 2 := by
    norm_num [certTw2x3, certTw2x3Base]
  simpa only [hc] using h

theorem certTw3x2_static : certTw3x2.checkStatic = true := by decide +kernel

theorem certTw3x2_bnb : bdfs certTw3x2.base.c certTw3x2.base.W.length 0 certTw3x2.mfactors = true := by
  show bdfs certTw3x2.base.c (16 + 6) 0 certTw3x2.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw3x2_p0, certTw3x2_p1, certTw3x2_p2, certTw3x2_p3, certTw3x2_p4, certTw3x2_p5, certTw3x2_p6, certTw3x2_p7, certTw3x2_p8, certTw3x2_p9, certTw3x2_p10, certTw3x2_p11, certTw3x2_p12, certTw3x2_p13, certTw3x2_p14, certTw3x2_p15, certTw3x2_p16, certTw3x2_p17, certTw3x2_p18, certTw3x2_p19, certTw3x2_p20, certTw3x2_p21, certTw3x2_p22, certTw3x2_p23, certTw3x2_p24, certTw3x2_p25, certTw3x2_p26, certTw3x2_p27, certTw3x2_p28, certTw3x2_p29, certTw3x2_p30, certTw3x2_p31, certTw3x2_p32, certTw3x2_p33, certTw3x2_p34, certTw3x2_p35, certTw3x2_p36, certTw3x2_p37, certTw3x2_p38, certTw3x2_p39, certTw3x2_p40, certTw3x2_p41, certTw3x2_p42, certTw3x2_p43, certTw3x2_p44, certTw3x2_p45, certTw3x2_p46, certTw3x2_p47, certTw3x2_p48, certTw3x2_p49, certTw3x2_p50, certTw3x2_p51, certTw3x2_p52, certTw3x2_p53, certTw3x2_p54, certTw3x2_p55, certTw3x2_p56, certTw3x2_p57, certTw3x2_p58, certTw3x2_p59, certTw3x2_p60, certTw3x2_p61, certTw3x2_p62, certTw3x2_p63]

theorem certTw3x2_sound : certTw3x2.Sound := certTw3x2.sound certTw3x2_static certTw3x2_bnb

theorem certTw3x2_valid : certTw3x2.base.validS certTw3x2.s = true := by
  have h := certTw3x2_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw3x2_life : certTw3x2.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(3, 2)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_3x2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (3, 2)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw3x2 certTw3x2_valid certTw3x2_sound rfl certTw3x2_life
    p hp x hx hsx
  have hc : (certTw3x2.base.c : ℝ) / certTw3x2.base.den = 1 / 2 := by
    norm_num [certTw3x2, certTw3x2Base]
  simpa only [hc] using h

theorem certTw2xm3_static : certTw2xm3.checkStatic = true := by decide +kernel

theorem certTw2xm3_bnb : bdfs certTw2xm3.base.c certTw2xm3.base.W.length 0 certTw2xm3.mfactors = true := by
  show bdfs certTw2xm3.base.c (16 + 6) 0 certTw2xm3.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw2xm3_p0, certTw2xm3_p1, certTw2xm3_p2, certTw2xm3_p3, certTw2xm3_p4, certTw2xm3_p5, certTw2xm3_p6, certTw2xm3_p7, certTw2xm3_p8, certTw2xm3_p9, certTw2xm3_p10, certTw2xm3_p11, certTw2xm3_p12, certTw2xm3_p13, certTw2xm3_p14, certTw2xm3_p15, certTw2xm3_p16, certTw2xm3_p17, certTw2xm3_p18, certTw2xm3_p19, certTw2xm3_p20, certTw2xm3_p21, certTw2xm3_p22, certTw2xm3_p23, certTw2xm3_p24, certTw2xm3_p25, certTw2xm3_p26, certTw2xm3_p27, certTw2xm3_p28, certTw2xm3_p29, certTw2xm3_p30, certTw2xm3_p31, certTw2xm3_p32, certTw2xm3_p33, certTw2xm3_p34, certTw2xm3_p35, certTw2xm3_p36, certTw2xm3_p37, certTw2xm3_p38, certTw2xm3_p39, certTw2xm3_p40, certTw2xm3_p41, certTw2xm3_p42, certTw2xm3_p43, certTw2xm3_p44, certTw2xm3_p45, certTw2xm3_p46, certTw2xm3_p47, certTw2xm3_p48, certTw2xm3_p49, certTw2xm3_p50, certTw2xm3_p51, certTw2xm3_p52, certTw2xm3_p53, certTw2xm3_p54, certTw2xm3_p55, certTw2xm3_p56, certTw2xm3_p57, certTw2xm3_p58, certTw2xm3_p59, certTw2xm3_p60, certTw2xm3_p61, certTw2xm3_p62, certTw2xm3_p63]

theorem certTw2xm3_sound : certTw2xm3.Sound := certTw2xm3.sound certTw2xm3_static certTw2xm3_bnb

theorem certTw2xm3_valid : certTw2xm3.base.validS certTw2xm3.s = true := by
  have h := certTw2xm3_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw2xm3_life : certTw2xm3.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(2, -3)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_2xm3 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (2, -3)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw2xm3 certTw2xm3_valid certTw2xm3_sound rfl certTw2xm3_life
    p hp x hx hsx
  have hc : (certTw2xm3.base.c : ℝ) / certTw2xm3.base.den = 1 / 2 := by
    norm_num [certTw2xm3, certTw2xm3Base]
  simpa only [hc] using h

theorem certTw3xm2_static : certTw3xm2.checkStatic = true := by decide +kernel

theorem certTw3xm2_bnb : bdfs certTw3xm2.base.c certTw3xm2.base.W.length 0 certTw3xm2.mfactors = true := by
  show bdfs certTw3xm2.base.c (16 + 6) 0 certTw3xm2.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTw3xm2_p0, certTw3xm2_p1, certTw3xm2_p2, certTw3xm2_p3, certTw3xm2_p4, certTw3xm2_p5, certTw3xm2_p6, certTw3xm2_p7, certTw3xm2_p8, certTw3xm2_p9, certTw3xm2_p10, certTw3xm2_p11, certTw3xm2_p12, certTw3xm2_p13, certTw3xm2_p14, certTw3xm2_p15, certTw3xm2_p16, certTw3xm2_p17, certTw3xm2_p18, certTw3xm2_p19, certTw3xm2_p20, certTw3xm2_p21, certTw3xm2_p22, certTw3xm2_p23, certTw3xm2_p24, certTw3xm2_p25, certTw3xm2_p26, certTw3xm2_p27, certTw3xm2_p28, certTw3xm2_p29, certTw3xm2_p30, certTw3xm2_p31, certTw3xm2_p32, certTw3xm2_p33, certTw3xm2_p34, certTw3xm2_p35, certTw3xm2_p36, certTw3xm2_p37, certTw3xm2_p38, certTw3xm2_p39, certTw3xm2_p40, certTw3xm2_p41, certTw3xm2_p42, certTw3xm2_p43, certTw3xm2_p44, certTw3xm2_p45, certTw3xm2_p46, certTw3xm2_p47, certTw3xm2_p48, certTw3xm2_p49, certTw3xm2_p50, certTw3xm2_p51, certTw3xm2_p52, certTw3xm2_p53, certTw3xm2_p54, certTw3xm2_p55, certTw3xm2_p56, certTw3xm2_p57, certTw3xm2_p58, certTw3xm2_p59, certTw3xm2_p60, certTw3xm2_p61, certTw3xm2_p62, certTw3xm2_p63]

theorem certTw3xm2_sound : certTw3xm2.Sound := certTw3xm2.sound certTw3xm2_static certTw3xm2_bnb

theorem certTw3xm2_valid : certTw3xm2.base.validS certTw3xm2.s = true := by
  have h := certTw3xm2_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTw3xm2_life : certTw3xm2.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- Oscillators invariant under the translation by `(3, -2)` have density at most `1/2`. -/
theorem oscillator_density_le_of_period_3xm2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (3, -2)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certTw3xm2 certTw3xm2_valid certTw3xm2_sound rfl certTw3xm2_life
    p hp x hx hsx
  have hc : (certTw3xm2.base.c : ℝ) / certTw3xm2.base.den = 1 / 2 := by
    norm_num [certTw3xm2, certTw3xm2Base]
  simpa only [hc] using h

/-! ### The diagonal case is exact: `3/8`

The period-4 oscillator `diagX 0` below (diagonal stripes, from the enumeration of the torus
`ℤ² / ⟨(8,0),(1,1)⟩`) is invariant under `(1, 1)` and has phases of density `1/4, 1/2, 1/4, 1/2`,
so its average density is `3/8`. -/

def diagTiles : List ℕ := [4765248520251902340, 14114827106351189895, 2599150398596026440, 4331916967358361720, 4765248520251902340]

def diagX (k : ℕ) : Config := perConfig 8 8 (diagTiles.getD k 0)

set_option maxHeartbeats 0 in
theorem diag_steps : ∀ k ∈ range 4, ∀ a ∈ range 8, ∀ c ∈ range 8,
    life (diagX k) ((a : ℤ), (c : ℤ)) = diagX (k + 1) ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem life_diagX (k : ℕ) (hk : k < 4) : life (diagX k) = diagX (k + 1) :=
  life_perConfig_eq 8 8 _ _ (by norm_num) (by norm_num) (diag_steps k (Finset.mem_range.mpr hk))

theorem iterate_diagX : ∀ k ≤ 4, life^[k] (diagX 0) = diagX k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), life_diagX k (by omega)]

theorem diagX_period : life^[4] (diagX 0) = diagX 0 := by
  rw [iterate_diagX 4 le_rfl]; rfl

set_option maxHeartbeats 0 in
theorem diag_shift_tile : ∀ a ∈ range 8, ∀ c ∈ range 8,
    diagX 0 ((a : ℤ) + 1, (c : ℤ) + 1) = diagX 0 ((a : ℤ), (c : ℤ)) := by
  decide +kernel

theorem diagX_shift (w : ℤ × ℤ) : diagX 0 (w + (1, 1)) = diagX 0 w := by
  have h1 : diagX 0 (w + (1, 1)) = diagX 0 ((w.1 % 8) + 1, (w.2 % 8) + 1) := by
    have := perConfig_add 8 8 (diagTiles.getD 0 0) w (1, 1)
    simpa [diagX, Prod.mk_add_mk] using this
  have h2 : diagX 0 w = diagX 0 (w.1 % 8, w.2 % 8) := perConfig_mod 8 8 _ w
  have e1 : 0 ≤ w.1 % 8 := Int.emod_nonneg _ (by norm_num)
  have e2 : 0 ≤ w.2 % 8 := Int.emod_nonneg _ (by norm_num)
  have l1 : w.1 % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have l2 : w.2 % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have := diag_shift_tile (w.1 % 8).toNat (by simp; omega) (w.2 % 8).toNat (by simp; omega)
  rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e2] at this
  rw [h1, h2, this]

set_option maxHeartbeats 0 in
theorem liveCount_diagX (k : ℕ) (hk : k < 4) (n : ℕ) :
    (liveCount (diagX k) (box (0, 0) (8 * n)) : ℝ) = (if k % 2 = 0 then 16 else 32) * n ^ 2 := by
  have h : ∀ k < 4, ∑ i ∈ range 8, ∑ j ∈ range 8,
      (if diagX k ((i : ℤ), (j : ℤ)) then (1 : ℕ) else 0) = if k % 2 = 0 then 16 else 32 := by
    decide +kernel
  have := liveCount_perConfig 8 8 (diagTiles.getD k 0) 8 _ dvd_rfl dvd_rfl (h k hk) n
  rw [diagX, this]
  split_ifs <;> push_cast <;> ring

theorem density_diagX (n : ℕ) (hn : 1 ≤ n) :
    phaseAvgDensity (diagX 0) 4 (0, 0) (8 * n) = 3 / 8 := by
  unfold phaseAvgDensity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [iterate_diagX 0 (by norm_num), iterate_diagX 1 (by norm_num), iterate_diagX 2 (by norm_num),
    iterate_diagX 3 (by norm_num), liveCount_diagX 0 (by norm_num), liveCount_diagX 1 (by norm_num),
    liveCount_diagX 2 (by norm_num), liveCount_diagX 3 (by norm_num)]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  norm_num
  field_simp
  ring

/-- **Oscillators invariant under the diagonal translation: the maximal density is exactly
`3/8`.**  Every such oscillator has density at most `3/8`, and no smaller constant works. -/
theorem diagonal_oscillator_density_sup :
    (∀ p : ℕ, 0 < p → ∀ x : Config, life^[p] x = x → (∀ w, x (w + (1, 1)) = x w) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 3 / 8 + ε) ∧
    ∀ c : ℝ, c < 3 / 8 → ¬ ∀ p : ℕ, 0 < p → ∀ x : Config, life^[p] x = x →
      (∀ w, x (w + (1, 1)) = x w) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
        phaseAvgDensity x p v n ≤ c + ε := by
  refine ⟨oscillator_density_le_of_period_1x1, fun c hc h => ?_⟩
  obtain ⟨N, hN⟩ := h 4 (by norm_num) (diagX 0) diagX_period diagX_shift ((3 / 8 - c) / 2)
    (by linarith)
  have h1 := hN (8 * (N + 1)) (by omega) (0, 0)
  rw [density_diagX (N + 1) (by omega)] at h1
  linarith
