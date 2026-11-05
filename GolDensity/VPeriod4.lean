import GolDensity.TwistedP2Core
import GolDensity.Certs.CertVper4Data
import GolDensity.Certs.CertVper4Bnb0
import GolDensity.Certs.CertVper4Bnb1
import GolDensity.Certs.CertVper4Bnb2
import GolDensity.Certs.CertVper4Bnb3
import GolDensity.Certs.CertVper4Bnb4
import GolDensity.Certs.CertVper4Bnb5
import GolDensity.Certs.CertVper4Bnb6
import GolDensity.Certs.CertVper4Bnb7

/-!
# Period-2 oscillators with vertical period 4

A period-2 oscillator invariant under the translation by `(0, 4)` lives on a cylinder of
circumference 4.  The certificate (`search/vper_cert.py 4`) uses a window of three columns of
the cylinder, all 4 rows and both generations, with `life` and `lifeBack` constraints taken
modulo `(0, 4)`; its horizontal transfer is minus the heaviest-walk potential of the graph of
column pairs (`search/vper_tight.c`), and a vertical and a time transfer spread the objective over
the middle column and both generations.  The value is exactly `1/2`.
-/

open Finset

set_option maxRecDepth 100000

theorem certVper4_static : certVper4.checkStatic = true := by decide +kernel

theorem certVper4_bnb : bdfs certVper4.base.c certVper4.base.W.length 0 certVper4.mfactors = true := by
  show bdfs certVper4.base.c (18 + 6) 0 certVper4.mfactors = true
  refine bdfs_of_prefixes _ 18 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certVper4_p0, certVper4_p1, certVper4_p2, certVper4_p3, certVper4_p4, certVper4_p5, certVper4_p6, certVper4_p7, certVper4_p8, certVper4_p9, certVper4_p10, certVper4_p11, certVper4_p12, certVper4_p13, certVper4_p14, certVper4_p15, certVper4_p16, certVper4_p17, certVper4_p18, certVper4_p19, certVper4_p20, certVper4_p21, certVper4_p22, certVper4_p23, certVper4_p24, certVper4_p25, certVper4_p26, certVper4_p27, certVper4_p28, certVper4_p29, certVper4_p30, certVper4_p31, certVper4_p32, certVper4_p33, certVper4_p34, certVper4_p35, certVper4_p36, certVper4_p37, certVper4_p38, certVper4_p39, certVper4_p40, certVper4_p41, certVper4_p42, certVper4_p43, certVper4_p44, certVper4_p45, certVper4_p46, certVper4_p47, certVper4_p48, certVper4_p49, certVper4_p50, certVper4_p51, certVper4_p52, certVper4_p53, certVper4_p54, certVper4_p55, certVper4_p56, certVper4_p57, certVper4_p58, certVper4_p59, certVper4_p60, certVper4_p61, certVper4_p62, certVper4_p63]

theorem certVper4_sound : certVper4.Sound := certVper4.sound certVper4_static certVper4_bnb

theorem certVper4_valid : certVper4.base.validS certVper4.s = true := by
  have h := certVper4_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certVper4_kind :
    certVper4.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

/-- **Period-2 oscillators with vertical period 4 have density at most `1/2`.** -/
theorem period2_density_le_half_of_vperiod4 : DensBound2 (0, 4) (1 / 2) := by
  intro x hx hsx
  have h := GCert.period2_density_le_periodic certVper4 certVper4_valid certVper4_sound rfl certVper4_kind
    x hx hsx
  have hc : (certVper4.base.c : ℝ) / certVper4.base.den = 1 / 2 := by
    norm_num [certVper4, certVper4Base]
  simpa only [hc] using h

/-- The same for horizontal period 4. -/
theorem period2_density_le_half_of_hperiod4 : DensBound2 (4, 0) (1 / 2) := by
  simpa [swapXY] using period2_density_le_half_of_vperiod4.swapXY
