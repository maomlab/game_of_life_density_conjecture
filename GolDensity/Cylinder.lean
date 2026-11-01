import GolDensity.General
import GolDensity.Certs.CertCylH1Data
import GolDensity.Certs.CertCylH1Bnb0
import GolDensity.Certs.CertCylH2Data
import GolDensity.Certs.CertCylH2Bnb0
import GolDensity.Certs.CertCylH3Data
import GolDensity.Certs.CertCylH3Bnb0
import GolDensity.Certs.CertCylH3Bnb1
import GolDensity.Certs.CertCylH3Bnb2
import GolDensity.Certs.CertCylH3Bnb3
import GolDensity.Certs.CertCylH4Data
import GolDensity.Certs.CertCylH4Bnb0
import GolDensity.Certs.CertCylH4Bnb1
import GolDensity.Certs.CertCylH4Bnb2
import GolDensity.Certs.CertCylH4Bnb3
import GolDensity.Certs.CertCylV1Data
import GolDensity.Certs.CertCylV1Bnb0
import GolDensity.Certs.CertCylV2Data
import GolDensity.Certs.CertCylV2Bnb0
import GolDensity.Certs.CertCylV3Data
import GolDensity.Certs.CertCylV3Bnb0
import GolDensity.Certs.CertCylV3Bnb1
import GolDensity.Certs.CertCylV3Bnb2
import GolDensity.Certs.CertCylV3Bnb3
import GolDensity.Certs.CertCylV4Data
import GolDensity.Certs.CertCylV4Bnb0
import GolDensity.Certs.CertCylV4Bnb1
import GolDensity.Certs.CertCylV4Bnb10
import GolDensity.Certs.CertCylV4Bnb11
import GolDensity.Certs.CertCylV4Bnb12
import GolDensity.Certs.CertCylV4Bnb13
import GolDensity.Certs.CertCylV4Bnb14
import GolDensity.Certs.CertCylV4Bnb15
import GolDensity.Certs.CertCylV4Bnb2
import GolDensity.Certs.CertCylV4Bnb3
import GolDensity.Certs.CertCylV4Bnb4
import GolDensity.Certs.CertCylV4Bnb5
import GolDensity.Certs.CertCylV4Bnb6
import GolDensity.Certs.CertCylV4Bnb7
import GolDensity.Certs.CertCylV4Bnb8
import GolDensity.Certs.CertCylV4Bnb9

/-!
# The conjecture for oscillators with a short period vector

An oscillator that is invariant under the translation by `(a, 0)` (or `(0, a)`) lives on a
cylinder of circumference `a`.  For such oscillators a certificate on a window of 3 rows and 2
generations wrapping once around the cylinder already gives exactly `1/2`
(`search/gcert_export.py`, checked by branch and bound through `GolDensity/General.lean`).  So the
oscillator density conjecture holds, for every time period, for all oscillators with one of these
period vectors.  For `a = 1` (every row constant) Life acts on the rows as elementary rule 22.
-/

set_option maxRecDepth 100000

theorem certCylH1_static : certCylH1.checkStatic = true := by decide +kernel

theorem certCylH1_bnb : bdfs certCylH1.base.c certCylH1.base.W.length 0 certCylH1.mfactors = true := by
  show bdfs certCylH1.base.c (4 + 2) 0 certCylH1.mfactors = true
  refine bdfs_of_prefixes _ 4 2 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1
  exacts [certCylH1_p0, certCylH1_p1, certCylH1_p2, certCylH1_p3]

theorem certCylH1_sound : certCylH1.Sound := certCylH1.sound certCylH1_static certCylH1_bnb

theorem certCylH1_valid : certCylH1.base.validS certCylH1.s = true := by
  have h := certCylH1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certCylH1_life : certCylH1.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with horizontal period 1 have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_h1 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (1, 0)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certCylH1 certCylH1_valid certCylH1_sound rfl certCylH1_life
    p hp x hx hsx
  have hc : (certCylH1.base.c : ℝ) / certCylH1.base.den = 1 / 2 := by
    norm_num [certCylH1, certCylH1Base]
  simpa only [hc] using h

theorem certCylH2_static : certCylH2.checkStatic = true := by decide +kernel

theorem certCylH2_bnb : bdfs certCylH2.base.c certCylH2.base.W.length 0 certCylH2.mfactors = true := by
  show bdfs certCylH2.base.c (6 + 6) 0 certCylH2.mfactors = true
  refine bdfs_of_prefixes _ 6 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certCylH2_p0, certCylH2_p1, certCylH2_p2, certCylH2_p3, certCylH2_p4, certCylH2_p5, certCylH2_p6, certCylH2_p7, certCylH2_p8, certCylH2_p9, certCylH2_p10, certCylH2_p11, certCylH2_p12, certCylH2_p13, certCylH2_p14, certCylH2_p15, certCylH2_p16, certCylH2_p17, certCylH2_p18, certCylH2_p19, certCylH2_p20, certCylH2_p21, certCylH2_p22, certCylH2_p23, certCylH2_p24, certCylH2_p25, certCylH2_p26, certCylH2_p27, certCylH2_p28, certCylH2_p29, certCylH2_p30, certCylH2_p31, certCylH2_p32, certCylH2_p33, certCylH2_p34, certCylH2_p35, certCylH2_p36, certCylH2_p37, certCylH2_p38, certCylH2_p39, certCylH2_p40, certCylH2_p41, certCylH2_p42, certCylH2_p43, certCylH2_p44, certCylH2_p45, certCylH2_p46, certCylH2_p47, certCylH2_p48, certCylH2_p49, certCylH2_p50, certCylH2_p51, certCylH2_p52, certCylH2_p53, certCylH2_p54, certCylH2_p55, certCylH2_p56, certCylH2_p57, certCylH2_p58, certCylH2_p59, certCylH2_p60, certCylH2_p61, certCylH2_p62, certCylH2_p63]

theorem certCylH2_sound : certCylH2.Sound := certCylH2.sound certCylH2_static certCylH2_bnb

theorem certCylH2_valid : certCylH2.base.validS certCylH2.s = true := by
  have h := certCylH2_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certCylH2_life : certCylH2.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with horizontal period 2 have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_h2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (2, 0)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certCylH2 certCylH2_valid certCylH2_sound rfl certCylH2_life
    p hp x hx hsx
  have hc : (certCylH2.base.c : ℝ) / certCylH2.base.den = 1 / 2 := by
    norm_num [certCylH2, certCylH2Base]
  simpa only [hc] using h

theorem certCylH3_static : certCylH3.checkStatic = true := by decide +kernel

theorem certCylH3_bnb : bdfs certCylH3.base.c certCylH3.base.W.length 0 certCylH3.mfactors = true := by
  show bdfs certCylH3.base.c (12 + 6) 0 certCylH3.mfactors = true
  refine bdfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certCylH3_p0, certCylH3_p1, certCylH3_p2, certCylH3_p3, certCylH3_p4, certCylH3_p5, certCylH3_p6, certCylH3_p7, certCylH3_p8, certCylH3_p9, certCylH3_p10, certCylH3_p11, certCylH3_p12, certCylH3_p13, certCylH3_p14, certCylH3_p15, certCylH3_p16, certCylH3_p17, certCylH3_p18, certCylH3_p19, certCylH3_p20, certCylH3_p21, certCylH3_p22, certCylH3_p23, certCylH3_p24, certCylH3_p25, certCylH3_p26, certCylH3_p27, certCylH3_p28, certCylH3_p29, certCylH3_p30, certCylH3_p31, certCylH3_p32, certCylH3_p33, certCylH3_p34, certCylH3_p35, certCylH3_p36, certCylH3_p37, certCylH3_p38, certCylH3_p39, certCylH3_p40, certCylH3_p41, certCylH3_p42, certCylH3_p43, certCylH3_p44, certCylH3_p45, certCylH3_p46, certCylH3_p47, certCylH3_p48, certCylH3_p49, certCylH3_p50, certCylH3_p51, certCylH3_p52, certCylH3_p53, certCylH3_p54, certCylH3_p55, certCylH3_p56, certCylH3_p57, certCylH3_p58, certCylH3_p59, certCylH3_p60, certCylH3_p61, certCylH3_p62, certCylH3_p63]

theorem certCylH3_sound : certCylH3.Sound := certCylH3.sound certCylH3_static certCylH3_bnb

theorem certCylH3_valid : certCylH3.base.validS certCylH3.s = true := by
  have h := certCylH3_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certCylH3_life : certCylH3.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with horizontal period 3 have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_h3 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (3, 0)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certCylH3 certCylH3_valid certCylH3_sound rfl certCylH3_life
    p hp x hx hsx
  have hc : (certCylH3.base.c : ℝ) / certCylH3.base.den = 1 / 2 := by
    norm_num [certCylH3, certCylH3Base]
  simpa only [hc] using h

theorem certCylH4_static : certCylH4.checkStatic = true := by decide +kernel

theorem certCylH4_bnb : bdfs certCylH4.base.c certCylH4.base.W.length 0 certCylH4.mfactors = true := by
  show bdfs certCylH4.base.c (18 + 6) 0 certCylH4.mfactors = true
  refine bdfs_of_prefixes _ 18 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certCylH4_p0, certCylH4_p1, certCylH4_p2, certCylH4_p3, certCylH4_p4, certCylH4_p5, certCylH4_p6, certCylH4_p7, certCylH4_p8, certCylH4_p9, certCylH4_p10, certCylH4_p11, certCylH4_p12, certCylH4_p13, certCylH4_p14, certCylH4_p15, certCylH4_p16, certCylH4_p17, certCylH4_p18, certCylH4_p19, certCylH4_p20, certCylH4_p21, certCylH4_p22, certCylH4_p23, certCylH4_p24, certCylH4_p25, certCylH4_p26, certCylH4_p27, certCylH4_p28, certCylH4_p29, certCylH4_p30, certCylH4_p31, certCylH4_p32, certCylH4_p33, certCylH4_p34, certCylH4_p35, certCylH4_p36, certCylH4_p37, certCylH4_p38, certCylH4_p39, certCylH4_p40, certCylH4_p41, certCylH4_p42, certCylH4_p43, certCylH4_p44, certCylH4_p45, certCylH4_p46, certCylH4_p47, certCylH4_p48, certCylH4_p49, certCylH4_p50, certCylH4_p51, certCylH4_p52, certCylH4_p53, certCylH4_p54, certCylH4_p55, certCylH4_p56, certCylH4_p57, certCylH4_p58, certCylH4_p59, certCylH4_p60, certCylH4_p61, certCylH4_p62, certCylH4_p63]

theorem certCylH4_sound : certCylH4.Sound := certCylH4.sound certCylH4_static certCylH4_bnb

theorem certCylH4_valid : certCylH4.base.validS certCylH4.s = true := by
  have h := certCylH4_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certCylH4_life : certCylH4.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with horizontal period 4 have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_h4 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (4, 0)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certCylH4 certCylH4_valid certCylH4_sound rfl certCylH4_life
    p hp x hx hsx
  have hc : (certCylH4.base.c : ℝ) / certCylH4.base.den = 1 / 2 := by
    norm_num [certCylH4, certCylH4Base]
  simpa only [hc] using h

theorem certCylV1_static : certCylV1.checkStatic = true := by decide +kernel

theorem certCylV1_bnb : bdfs certCylV1.base.c certCylV1.base.W.length 0 certCylV1.mfactors = true := by
  show bdfs certCylV1.base.c (4 + 2) 0 certCylV1.mfactors = true
  refine bdfs_of_prefixes _ 4 2 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1
  exacts [certCylV1_p0, certCylV1_p1, certCylV1_p2, certCylV1_p3]

theorem certCylV1_sound : certCylV1.Sound := certCylV1.sound certCylV1_static certCylV1_bnb

theorem certCylV1_valid : certCylV1.base.validS certCylV1.s = true := by
  have h := certCylV1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certCylV1_life : certCylV1.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with vertical period 1 have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_v1 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (0, 1)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certCylV1 certCylV1_valid certCylV1_sound rfl certCylV1_life
    p hp x hx hsx
  have hc : (certCylV1.base.c : ℝ) / certCylV1.base.den = 1 / 2 := by
    norm_num [certCylV1, certCylV1Base]
  simpa only [hc] using h

theorem certCylV2_static : certCylV2.checkStatic = true := by decide +kernel

theorem certCylV2_bnb : bdfs certCylV2.base.c certCylV2.base.W.length 0 certCylV2.mfactors = true := by
  show bdfs certCylV2.base.c (6 + 6) 0 certCylV2.mfactors = true
  refine bdfs_of_prefixes _ 6 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certCylV2_p0, certCylV2_p1, certCylV2_p2, certCylV2_p3, certCylV2_p4, certCylV2_p5, certCylV2_p6, certCylV2_p7, certCylV2_p8, certCylV2_p9, certCylV2_p10, certCylV2_p11, certCylV2_p12, certCylV2_p13, certCylV2_p14, certCylV2_p15, certCylV2_p16, certCylV2_p17, certCylV2_p18, certCylV2_p19, certCylV2_p20, certCylV2_p21, certCylV2_p22, certCylV2_p23, certCylV2_p24, certCylV2_p25, certCylV2_p26, certCylV2_p27, certCylV2_p28, certCylV2_p29, certCylV2_p30, certCylV2_p31, certCylV2_p32, certCylV2_p33, certCylV2_p34, certCylV2_p35, certCylV2_p36, certCylV2_p37, certCylV2_p38, certCylV2_p39, certCylV2_p40, certCylV2_p41, certCylV2_p42, certCylV2_p43, certCylV2_p44, certCylV2_p45, certCylV2_p46, certCylV2_p47, certCylV2_p48, certCylV2_p49, certCylV2_p50, certCylV2_p51, certCylV2_p52, certCylV2_p53, certCylV2_p54, certCylV2_p55, certCylV2_p56, certCylV2_p57, certCylV2_p58, certCylV2_p59, certCylV2_p60, certCylV2_p61, certCylV2_p62, certCylV2_p63]

theorem certCylV2_sound : certCylV2.Sound := certCylV2.sound certCylV2_static certCylV2_bnb

theorem certCylV2_valid : certCylV2.base.validS certCylV2.s = true := by
  have h := certCylV2_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certCylV2_life : certCylV2.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with vertical period 2 have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_v2 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (0, 2)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certCylV2 certCylV2_valid certCylV2_sound rfl certCylV2_life
    p hp x hx hsx
  have hc : (certCylV2.base.c : ℝ) / certCylV2.base.den = 1 / 2 := by
    norm_num [certCylV2, certCylV2Base]
  simpa only [hc] using h

theorem certCylV3_static : certCylV3.checkStatic = true := by decide +kernel

theorem certCylV3_bnb : bdfs certCylV3.base.c certCylV3.base.W.length 0 certCylV3.mfactors = true := by
  show bdfs certCylV3.base.c (12 + 6) 0 certCylV3.mfactors = true
  refine bdfs_of_prefixes _ 12 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certCylV3_p0, certCylV3_p1, certCylV3_p2, certCylV3_p3, certCylV3_p4, certCylV3_p5, certCylV3_p6, certCylV3_p7, certCylV3_p8, certCylV3_p9, certCylV3_p10, certCylV3_p11, certCylV3_p12, certCylV3_p13, certCylV3_p14, certCylV3_p15, certCylV3_p16, certCylV3_p17, certCylV3_p18, certCylV3_p19, certCylV3_p20, certCylV3_p21, certCylV3_p22, certCylV3_p23, certCylV3_p24, certCylV3_p25, certCylV3_p26, certCylV3_p27, certCylV3_p28, certCylV3_p29, certCylV3_p30, certCylV3_p31, certCylV3_p32, certCylV3_p33, certCylV3_p34, certCylV3_p35, certCylV3_p36, certCylV3_p37, certCylV3_p38, certCylV3_p39, certCylV3_p40, certCylV3_p41, certCylV3_p42, certCylV3_p43, certCylV3_p44, certCylV3_p45, certCylV3_p46, certCylV3_p47, certCylV3_p48, certCylV3_p49, certCylV3_p50, certCylV3_p51, certCylV3_p52, certCylV3_p53, certCylV3_p54, certCylV3_p55, certCylV3_p56, certCylV3_p57, certCylV3_p58, certCylV3_p59, certCylV3_p60, certCylV3_p61, certCylV3_p62, certCylV3_p63]

theorem certCylV3_sound : certCylV3.Sound := certCylV3.sound certCylV3_static certCylV3_bnb

theorem certCylV3_valid : certCylV3.base.validS certCylV3.s = true := by
  have h := certCylV3_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certCylV3_life : certCylV3.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with vertical period 3 have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_v3 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (0, 3)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certCylV3 certCylV3_valid certCylV3_sound rfl certCylV3_life
    p hp x hx hsx
  have hc : (certCylV3.base.c : ℝ) / certCylV3.base.den = 1 / 2 := by
    norm_num [certCylV3, certCylV3Base]
  simpa only [hc] using h

theorem certCylV4_static : certCylV4.checkStatic = true := by decide +kernel

theorem certCylV4_bnb : bdfs certCylV4.base.c certCylV4.base.W.length 0 certCylV4.mfactors = true := by
  show bdfs certCylV4.base.c (14 + 10) 0 certCylV4.mfactors = true
  refine bdfs_of_prefixes _ 14 10 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;> cases v8 <;> cases v9
  exacts [certCylV4_p0, certCylV4_p1, certCylV4_p2, certCylV4_p3, certCylV4_p4, certCylV4_p5, certCylV4_p6, certCylV4_p7, certCylV4_p8, certCylV4_p9, certCylV4_p10, certCylV4_p11, certCylV4_p12, certCylV4_p13, certCylV4_p14, certCylV4_p15, certCylV4_p16, certCylV4_p17, certCylV4_p18, certCylV4_p19, certCylV4_p20, certCylV4_p21, certCylV4_p22, certCylV4_p23, certCylV4_p24, certCylV4_p25, certCylV4_p26, certCylV4_p27, certCylV4_p28, certCylV4_p29, certCylV4_p30, certCylV4_p31, certCylV4_p32, certCylV4_p33, certCylV4_p34, certCylV4_p35, certCylV4_p36, certCylV4_p37, certCylV4_p38, certCylV4_p39, certCylV4_p40, certCylV4_p41, certCylV4_p42, certCylV4_p43, certCylV4_p44, certCylV4_p45, certCylV4_p46, certCylV4_p47, certCylV4_p48, certCylV4_p49, certCylV4_p50, certCylV4_p51, certCylV4_p52, certCylV4_p53, certCylV4_p54, certCylV4_p55, certCylV4_p56, certCylV4_p57, certCylV4_p58, certCylV4_p59, certCylV4_p60, certCylV4_p61, certCylV4_p62, certCylV4_p63, certCylV4_p64, certCylV4_p65, certCylV4_p66, certCylV4_p67, certCylV4_p68, certCylV4_p69, certCylV4_p70, certCylV4_p71, certCylV4_p72, certCylV4_p73, certCylV4_p74, certCylV4_p75, certCylV4_p76, certCylV4_p77, certCylV4_p78, certCylV4_p79, certCylV4_p80, certCylV4_p81, certCylV4_p82, certCylV4_p83, certCylV4_p84, certCylV4_p85, certCylV4_p86, certCylV4_p87, certCylV4_p88, certCylV4_p89, certCylV4_p90, certCylV4_p91, certCylV4_p92, certCylV4_p93, certCylV4_p94, certCylV4_p95, certCylV4_p96, certCylV4_p97, certCylV4_p98, certCylV4_p99, certCylV4_p100, certCylV4_p101, certCylV4_p102, certCylV4_p103, certCylV4_p104, certCylV4_p105, certCylV4_p106, certCylV4_p107, certCylV4_p108, certCylV4_p109, certCylV4_p110, certCylV4_p111, certCylV4_p112, certCylV4_p113, certCylV4_p114, certCylV4_p115, certCylV4_p116, certCylV4_p117, certCylV4_p118, certCylV4_p119, certCylV4_p120, certCylV4_p121, certCylV4_p122, certCylV4_p123, certCylV4_p124, certCylV4_p125, certCylV4_p126, certCylV4_p127, certCylV4_p128, certCylV4_p129, certCylV4_p130, certCylV4_p131, certCylV4_p132, certCylV4_p133, certCylV4_p134, certCylV4_p135, certCylV4_p136, certCylV4_p137, certCylV4_p138, certCylV4_p139, certCylV4_p140, certCylV4_p141, certCylV4_p142, certCylV4_p143, certCylV4_p144, certCylV4_p145, certCylV4_p146, certCylV4_p147, certCylV4_p148, certCylV4_p149, certCylV4_p150, certCylV4_p151, certCylV4_p152, certCylV4_p153, certCylV4_p154, certCylV4_p155, certCylV4_p156, certCylV4_p157, certCylV4_p158, certCylV4_p159, certCylV4_p160, certCylV4_p161, certCylV4_p162, certCylV4_p163, certCylV4_p164, certCylV4_p165, certCylV4_p166, certCylV4_p167, certCylV4_p168, certCylV4_p169, certCylV4_p170, certCylV4_p171, certCylV4_p172, certCylV4_p173, certCylV4_p174, certCylV4_p175, certCylV4_p176, certCylV4_p177, certCylV4_p178, certCylV4_p179, certCylV4_p180, certCylV4_p181, certCylV4_p182, certCylV4_p183, certCylV4_p184, certCylV4_p185, certCylV4_p186, certCylV4_p187, certCylV4_p188, certCylV4_p189, certCylV4_p190, certCylV4_p191, certCylV4_p192, certCylV4_p193, certCylV4_p194, certCylV4_p195, certCylV4_p196, certCylV4_p197, certCylV4_p198, certCylV4_p199, certCylV4_p200, certCylV4_p201, certCylV4_p202, certCylV4_p203, certCylV4_p204, certCylV4_p205, certCylV4_p206, certCylV4_p207, certCylV4_p208, certCylV4_p209, certCylV4_p210, certCylV4_p211, certCylV4_p212, certCylV4_p213, certCylV4_p214, certCylV4_p215, certCylV4_p216, certCylV4_p217, certCylV4_p218, certCylV4_p219, certCylV4_p220, certCylV4_p221, certCylV4_p222, certCylV4_p223, certCylV4_p224, certCylV4_p225, certCylV4_p226, certCylV4_p227, certCylV4_p228, certCylV4_p229, certCylV4_p230, certCylV4_p231, certCylV4_p232, certCylV4_p233, certCylV4_p234, certCylV4_p235, certCylV4_p236, certCylV4_p237, certCylV4_p238, certCylV4_p239, certCylV4_p240, certCylV4_p241, certCylV4_p242, certCylV4_p243, certCylV4_p244, certCylV4_p245, certCylV4_p246, certCylV4_p247, certCylV4_p248, certCylV4_p249, certCylV4_p250, certCylV4_p251, certCylV4_p252, certCylV4_p253, certCylV4_p254, certCylV4_p255, certCylV4_p256, certCylV4_p257, certCylV4_p258, certCylV4_p259, certCylV4_p260, certCylV4_p261, certCylV4_p262, certCylV4_p263, certCylV4_p264, certCylV4_p265, certCylV4_p266, certCylV4_p267, certCylV4_p268, certCylV4_p269, certCylV4_p270, certCylV4_p271, certCylV4_p272, certCylV4_p273, certCylV4_p274, certCylV4_p275, certCylV4_p276, certCylV4_p277, certCylV4_p278, certCylV4_p279, certCylV4_p280, certCylV4_p281, certCylV4_p282, certCylV4_p283, certCylV4_p284, certCylV4_p285, certCylV4_p286, certCylV4_p287, certCylV4_p288, certCylV4_p289, certCylV4_p290, certCylV4_p291, certCylV4_p292, certCylV4_p293, certCylV4_p294, certCylV4_p295, certCylV4_p296, certCylV4_p297, certCylV4_p298, certCylV4_p299, certCylV4_p300, certCylV4_p301, certCylV4_p302, certCylV4_p303, certCylV4_p304, certCylV4_p305, certCylV4_p306, certCylV4_p307, certCylV4_p308, certCylV4_p309, certCylV4_p310, certCylV4_p311, certCylV4_p312, certCylV4_p313, certCylV4_p314, certCylV4_p315, certCylV4_p316, certCylV4_p317, certCylV4_p318, certCylV4_p319, certCylV4_p320, certCylV4_p321, certCylV4_p322, certCylV4_p323, certCylV4_p324, certCylV4_p325, certCylV4_p326, certCylV4_p327, certCylV4_p328, certCylV4_p329, certCylV4_p330, certCylV4_p331, certCylV4_p332, certCylV4_p333, certCylV4_p334, certCylV4_p335, certCylV4_p336, certCylV4_p337, certCylV4_p338, certCylV4_p339, certCylV4_p340, certCylV4_p341, certCylV4_p342, certCylV4_p343, certCylV4_p344, certCylV4_p345, certCylV4_p346, certCylV4_p347, certCylV4_p348, certCylV4_p349, certCylV4_p350, certCylV4_p351, certCylV4_p352, certCylV4_p353, certCylV4_p354, certCylV4_p355, certCylV4_p356, certCylV4_p357, certCylV4_p358, certCylV4_p359, certCylV4_p360, certCylV4_p361, certCylV4_p362, certCylV4_p363, certCylV4_p364, certCylV4_p365, certCylV4_p366, certCylV4_p367, certCylV4_p368, certCylV4_p369, certCylV4_p370, certCylV4_p371, certCylV4_p372, certCylV4_p373, certCylV4_p374, certCylV4_p375, certCylV4_p376, certCylV4_p377, certCylV4_p378, certCylV4_p379, certCylV4_p380, certCylV4_p381, certCylV4_p382, certCylV4_p383, certCylV4_p384, certCylV4_p385, certCylV4_p386, certCylV4_p387, certCylV4_p388, certCylV4_p389, certCylV4_p390, certCylV4_p391, certCylV4_p392, certCylV4_p393, certCylV4_p394, certCylV4_p395, certCylV4_p396, certCylV4_p397, certCylV4_p398, certCylV4_p399, certCylV4_p400, certCylV4_p401, certCylV4_p402, certCylV4_p403, certCylV4_p404, certCylV4_p405, certCylV4_p406, certCylV4_p407, certCylV4_p408, certCylV4_p409, certCylV4_p410, certCylV4_p411, certCylV4_p412, certCylV4_p413, certCylV4_p414, certCylV4_p415, certCylV4_p416, certCylV4_p417, certCylV4_p418, certCylV4_p419, certCylV4_p420, certCylV4_p421, certCylV4_p422, certCylV4_p423, certCylV4_p424, certCylV4_p425, certCylV4_p426, certCylV4_p427, certCylV4_p428, certCylV4_p429, certCylV4_p430, certCylV4_p431, certCylV4_p432, certCylV4_p433, certCylV4_p434, certCylV4_p435, certCylV4_p436, certCylV4_p437, certCylV4_p438, certCylV4_p439, certCylV4_p440, certCylV4_p441, certCylV4_p442, certCylV4_p443, certCylV4_p444, certCylV4_p445, certCylV4_p446, certCylV4_p447, certCylV4_p448, certCylV4_p449, certCylV4_p450, certCylV4_p451, certCylV4_p452, certCylV4_p453, certCylV4_p454, certCylV4_p455, certCylV4_p456, certCylV4_p457, certCylV4_p458, certCylV4_p459, certCylV4_p460, certCylV4_p461, certCylV4_p462, certCylV4_p463, certCylV4_p464, certCylV4_p465, certCylV4_p466, certCylV4_p467, certCylV4_p468, certCylV4_p469, certCylV4_p470, certCylV4_p471, certCylV4_p472, certCylV4_p473, certCylV4_p474, certCylV4_p475, certCylV4_p476, certCylV4_p477, certCylV4_p478, certCylV4_p479, certCylV4_p480, certCylV4_p481, certCylV4_p482, certCylV4_p483, certCylV4_p484, certCylV4_p485, certCylV4_p486, certCylV4_p487, certCylV4_p488, certCylV4_p489, certCylV4_p490, certCylV4_p491, certCylV4_p492, certCylV4_p493, certCylV4_p494, certCylV4_p495, certCylV4_p496, certCylV4_p497, certCylV4_p498, certCylV4_p499, certCylV4_p500, certCylV4_p501, certCylV4_p502, certCylV4_p503, certCylV4_p504, certCylV4_p505, certCylV4_p506, certCylV4_p507, certCylV4_p508, certCylV4_p509, certCylV4_p510, certCylV4_p511, certCylV4_p512, certCylV4_p513, certCylV4_p514, certCylV4_p515, certCylV4_p516, certCylV4_p517, certCylV4_p518, certCylV4_p519, certCylV4_p520, certCylV4_p521, certCylV4_p522, certCylV4_p523, certCylV4_p524, certCylV4_p525, certCylV4_p526, certCylV4_p527, certCylV4_p528, certCylV4_p529, certCylV4_p530, certCylV4_p531, certCylV4_p532, certCylV4_p533, certCylV4_p534, certCylV4_p535, certCylV4_p536, certCylV4_p537, certCylV4_p538, certCylV4_p539, certCylV4_p540, certCylV4_p541, certCylV4_p542, certCylV4_p543, certCylV4_p544, certCylV4_p545, certCylV4_p546, certCylV4_p547, certCylV4_p548, certCylV4_p549, certCylV4_p550, certCylV4_p551, certCylV4_p552, certCylV4_p553, certCylV4_p554, certCylV4_p555, certCylV4_p556, certCylV4_p557, certCylV4_p558, certCylV4_p559, certCylV4_p560, certCylV4_p561, certCylV4_p562, certCylV4_p563, certCylV4_p564, certCylV4_p565, certCylV4_p566, certCylV4_p567, certCylV4_p568, certCylV4_p569, certCylV4_p570, certCylV4_p571, certCylV4_p572, certCylV4_p573, certCylV4_p574, certCylV4_p575, certCylV4_p576, certCylV4_p577, certCylV4_p578, certCylV4_p579, certCylV4_p580, certCylV4_p581, certCylV4_p582, certCylV4_p583, certCylV4_p584, certCylV4_p585, certCylV4_p586, certCylV4_p587, certCylV4_p588, certCylV4_p589, certCylV4_p590, certCylV4_p591, certCylV4_p592, certCylV4_p593, certCylV4_p594, certCylV4_p595, certCylV4_p596, certCylV4_p597, certCylV4_p598, certCylV4_p599, certCylV4_p600, certCylV4_p601, certCylV4_p602, certCylV4_p603, certCylV4_p604, certCylV4_p605, certCylV4_p606, certCylV4_p607, certCylV4_p608, certCylV4_p609, certCylV4_p610, certCylV4_p611, certCylV4_p612, certCylV4_p613, certCylV4_p614, certCylV4_p615, certCylV4_p616, certCylV4_p617, certCylV4_p618, certCylV4_p619, certCylV4_p620, certCylV4_p621, certCylV4_p622, certCylV4_p623, certCylV4_p624, certCylV4_p625, certCylV4_p626, certCylV4_p627, certCylV4_p628, certCylV4_p629, certCylV4_p630, certCylV4_p631, certCylV4_p632, certCylV4_p633, certCylV4_p634, certCylV4_p635, certCylV4_p636, certCylV4_p637, certCylV4_p638, certCylV4_p639, certCylV4_p640, certCylV4_p641, certCylV4_p642, certCylV4_p643, certCylV4_p644, certCylV4_p645, certCylV4_p646, certCylV4_p647, certCylV4_p648, certCylV4_p649, certCylV4_p650, certCylV4_p651, certCylV4_p652, certCylV4_p653, certCylV4_p654, certCylV4_p655, certCylV4_p656, certCylV4_p657, certCylV4_p658, certCylV4_p659, certCylV4_p660, certCylV4_p661, certCylV4_p662, certCylV4_p663, certCylV4_p664, certCylV4_p665, certCylV4_p666, certCylV4_p667, certCylV4_p668, certCylV4_p669, certCylV4_p670, certCylV4_p671, certCylV4_p672, certCylV4_p673, certCylV4_p674, certCylV4_p675, certCylV4_p676, certCylV4_p677, certCylV4_p678, certCylV4_p679, certCylV4_p680, certCylV4_p681, certCylV4_p682, certCylV4_p683, certCylV4_p684, certCylV4_p685, certCylV4_p686, certCylV4_p687, certCylV4_p688, certCylV4_p689, certCylV4_p690, certCylV4_p691, certCylV4_p692, certCylV4_p693, certCylV4_p694, certCylV4_p695, certCylV4_p696, certCylV4_p697, certCylV4_p698, certCylV4_p699, certCylV4_p700, certCylV4_p701, certCylV4_p702, certCylV4_p703, certCylV4_p704, certCylV4_p705, certCylV4_p706, certCylV4_p707, certCylV4_p708, certCylV4_p709, certCylV4_p710, certCylV4_p711, certCylV4_p712, certCylV4_p713, certCylV4_p714, certCylV4_p715, certCylV4_p716, certCylV4_p717, certCylV4_p718, certCylV4_p719, certCylV4_p720, certCylV4_p721, certCylV4_p722, certCylV4_p723, certCylV4_p724, certCylV4_p725, certCylV4_p726, certCylV4_p727, certCylV4_p728, certCylV4_p729, certCylV4_p730, certCylV4_p731, certCylV4_p732, certCylV4_p733, certCylV4_p734, certCylV4_p735, certCylV4_p736, certCylV4_p737, certCylV4_p738, certCylV4_p739, certCylV4_p740, certCylV4_p741, certCylV4_p742, certCylV4_p743, certCylV4_p744, certCylV4_p745, certCylV4_p746, certCylV4_p747, certCylV4_p748, certCylV4_p749, certCylV4_p750, certCylV4_p751, certCylV4_p752, certCylV4_p753, certCylV4_p754, certCylV4_p755, certCylV4_p756, certCylV4_p757, certCylV4_p758, certCylV4_p759, certCylV4_p760, certCylV4_p761, certCylV4_p762, certCylV4_p763, certCylV4_p764, certCylV4_p765, certCylV4_p766, certCylV4_p767, certCylV4_p768, certCylV4_p769, certCylV4_p770, certCylV4_p771, certCylV4_p772, certCylV4_p773, certCylV4_p774, certCylV4_p775, certCylV4_p776, certCylV4_p777, certCylV4_p778, certCylV4_p779, certCylV4_p780, certCylV4_p781, certCylV4_p782, certCylV4_p783, certCylV4_p784, certCylV4_p785, certCylV4_p786, certCylV4_p787, certCylV4_p788, certCylV4_p789, certCylV4_p790, certCylV4_p791, certCylV4_p792, certCylV4_p793, certCylV4_p794, certCylV4_p795, certCylV4_p796, certCylV4_p797, certCylV4_p798, certCylV4_p799, certCylV4_p800, certCylV4_p801, certCylV4_p802, certCylV4_p803, certCylV4_p804, certCylV4_p805, certCylV4_p806, certCylV4_p807, certCylV4_p808, certCylV4_p809, certCylV4_p810, certCylV4_p811, certCylV4_p812, certCylV4_p813, certCylV4_p814, certCylV4_p815, certCylV4_p816, certCylV4_p817, certCylV4_p818, certCylV4_p819, certCylV4_p820, certCylV4_p821, certCylV4_p822, certCylV4_p823, certCylV4_p824, certCylV4_p825, certCylV4_p826, certCylV4_p827, certCylV4_p828, certCylV4_p829, certCylV4_p830, certCylV4_p831, certCylV4_p832, certCylV4_p833, certCylV4_p834, certCylV4_p835, certCylV4_p836, certCylV4_p837, certCylV4_p838, certCylV4_p839, certCylV4_p840, certCylV4_p841, certCylV4_p842, certCylV4_p843, certCylV4_p844, certCylV4_p845, certCylV4_p846, certCylV4_p847, certCylV4_p848, certCylV4_p849, certCylV4_p850, certCylV4_p851, certCylV4_p852, certCylV4_p853, certCylV4_p854, certCylV4_p855, certCylV4_p856, certCylV4_p857, certCylV4_p858, certCylV4_p859, certCylV4_p860, certCylV4_p861, certCylV4_p862, certCylV4_p863, certCylV4_p864, certCylV4_p865, certCylV4_p866, certCylV4_p867, certCylV4_p868, certCylV4_p869, certCylV4_p870, certCylV4_p871, certCylV4_p872, certCylV4_p873, certCylV4_p874, certCylV4_p875, certCylV4_p876, certCylV4_p877, certCylV4_p878, certCylV4_p879, certCylV4_p880, certCylV4_p881, certCylV4_p882, certCylV4_p883, certCylV4_p884, certCylV4_p885, certCylV4_p886, certCylV4_p887, certCylV4_p888, certCylV4_p889, certCylV4_p890, certCylV4_p891, certCylV4_p892, certCylV4_p893, certCylV4_p894, certCylV4_p895, certCylV4_p896, certCylV4_p897, certCylV4_p898, certCylV4_p899, certCylV4_p900, certCylV4_p901, certCylV4_p902, certCylV4_p903, certCylV4_p904, certCylV4_p905, certCylV4_p906, certCylV4_p907, certCylV4_p908, certCylV4_p909, certCylV4_p910, certCylV4_p911, certCylV4_p912, certCylV4_p913, certCylV4_p914, certCylV4_p915, certCylV4_p916, certCylV4_p917, certCylV4_p918, certCylV4_p919, certCylV4_p920, certCylV4_p921, certCylV4_p922, certCylV4_p923, certCylV4_p924, certCylV4_p925, certCylV4_p926, certCylV4_p927, certCylV4_p928, certCylV4_p929, certCylV4_p930, certCylV4_p931, certCylV4_p932, certCylV4_p933, certCylV4_p934, certCylV4_p935, certCylV4_p936, certCylV4_p937, certCylV4_p938, certCylV4_p939, certCylV4_p940, certCylV4_p941, certCylV4_p942, certCylV4_p943, certCylV4_p944, certCylV4_p945, certCylV4_p946, certCylV4_p947, certCylV4_p948, certCylV4_p949, certCylV4_p950, certCylV4_p951, certCylV4_p952, certCylV4_p953, certCylV4_p954, certCylV4_p955, certCylV4_p956, certCylV4_p957, certCylV4_p958, certCylV4_p959, certCylV4_p960, certCylV4_p961, certCylV4_p962, certCylV4_p963, certCylV4_p964, certCylV4_p965, certCylV4_p966, certCylV4_p967, certCylV4_p968, certCylV4_p969, certCylV4_p970, certCylV4_p971, certCylV4_p972, certCylV4_p973, certCylV4_p974, certCylV4_p975, certCylV4_p976, certCylV4_p977, certCylV4_p978, certCylV4_p979, certCylV4_p980, certCylV4_p981, certCylV4_p982, certCylV4_p983, certCylV4_p984, certCylV4_p985, certCylV4_p986, certCylV4_p987, certCylV4_p988, certCylV4_p989, certCylV4_p990, certCylV4_p991, certCylV4_p992, certCylV4_p993, certCylV4_p994, certCylV4_p995, certCylV4_p996, certCylV4_p997, certCylV4_p998, certCylV4_p999, certCylV4_p1000, certCylV4_p1001, certCylV4_p1002, certCylV4_p1003, certCylV4_p1004, certCylV4_p1005, certCylV4_p1006, certCylV4_p1007, certCylV4_p1008, certCylV4_p1009, certCylV4_p1010, certCylV4_p1011, certCylV4_p1012, certCylV4_p1013, certCylV4_p1014, certCylV4_p1015, certCylV4_p1016, certCylV4_p1017, certCylV4_p1018, certCylV4_p1019, certCylV4_p1020, certCylV4_p1021, certCylV4_p1022, certCylV4_p1023]

theorem certCylV4_sound : certCylV4.Sound := certCylV4.sound certCylV4_static certCylV4_bnb

theorem certCylV4_valid : certCylV4.base.validS certCylV4.s = true := by
  have h := certCylV4_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certCylV4_life : certCylV4.base.cons.all (fun K => K.kind == .life) = true := by decide +kernel

/-- **Oscillators with vertical period 4 have density at most `1/2`** (every time period). -/
theorem oscillator_density_le_half_of_period_v4 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) (hsx : ∀ w, x (w + (0, 4)) = x w) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + ε := by
  have h := GCert.oscillator_density_le_periodic certCylV4 certCylV4_valid certCylV4_sound rfl certCylV4_life
    p hp x hx hsx
  have hc : (certCylV4.base.c : ℝ) / certCylV4.base.den = 1 / 2 := by
    norm_num [certCylV4, certCylV4Base]
  simpa only [hc] using h
