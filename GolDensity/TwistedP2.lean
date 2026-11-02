import GolDensity.TwistedP2Core
import GolDensity.Certs.CertTwP24x1Data
import GolDensity.Certs.CertTwP24x1Bnb0
import GolDensity.Certs.CertTwP24x1Bnb1
import GolDensity.Certs.CertTwP24x1Bnb2
import GolDensity.Certs.CertTwP24x1Bnb3

/-!
# Period-2 oscillators invariant under the twisted translations the given vectors

The first translations beyond `oscillator_density_le_half_of_short_period` (`|s|² ≤ 16`).  For
period 2 the twisted window of `search/twist.py` (two generations of the representatives with
`|d| ≤ D`) also carries `lifeBack` constraints (`period2=True`), and the certificate LP has value
exactly `1/2` (`search/gcert_export.py twist2`).  The bound is the exact maximal cycle mean of the
one-dimensional rule that Life induces on configurations invariant under `(s, 1)`
(`search/p2_vector_maxmean.py`), and it is attained for `(4, 1)` by vertical stripes.
-/

open Finset

set_option maxRecDepth 100000

theorem certTwP24x1_static : certTwP24x1.checkStatic = true := by decide +kernel

theorem certTwP24x1_bnb : bdfs certTwP24x1.base.c certTwP24x1.base.W.length 0 certTwP24x1.mfactors = true := by
  show bdfs certTwP24x1.base.c (16 + 6) 0 certTwP24x1.mfactors = true
  refine bdfs_of_prefixes _ 16 6 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5
  exacts [certTwP24x1_p0, certTwP24x1_p1, certTwP24x1_p2, certTwP24x1_p3, certTwP24x1_p4, certTwP24x1_p5, certTwP24x1_p6, certTwP24x1_p7, certTwP24x1_p8, certTwP24x1_p9, certTwP24x1_p10, certTwP24x1_p11, certTwP24x1_p12, certTwP24x1_p13, certTwP24x1_p14, certTwP24x1_p15, certTwP24x1_p16, certTwP24x1_p17, certTwP24x1_p18, certTwP24x1_p19, certTwP24x1_p20, certTwP24x1_p21, certTwP24x1_p22, certTwP24x1_p23, certTwP24x1_p24, certTwP24x1_p25, certTwP24x1_p26, certTwP24x1_p27, certTwP24x1_p28, certTwP24x1_p29, certTwP24x1_p30, certTwP24x1_p31, certTwP24x1_p32, certTwP24x1_p33, certTwP24x1_p34, certTwP24x1_p35, certTwP24x1_p36, certTwP24x1_p37, certTwP24x1_p38, certTwP24x1_p39, certTwP24x1_p40, certTwP24x1_p41, certTwP24x1_p42, certTwP24x1_p43, certTwP24x1_p44, certTwP24x1_p45, certTwP24x1_p46, certTwP24x1_p47, certTwP24x1_p48, certTwP24x1_p49, certTwP24x1_p50, certTwP24x1_p51, certTwP24x1_p52, certTwP24x1_p53, certTwP24x1_p54, certTwP24x1_p55, certTwP24x1_p56, certTwP24x1_p57, certTwP24x1_p58, certTwP24x1_p59, certTwP24x1_p60, certTwP24x1_p61, certTwP24x1_p62, certTwP24x1_p63]

theorem certTwP24x1_sound : certTwP24x1.Sound := certTwP24x1.sound certTwP24x1_static certTwP24x1_bnb

theorem certTwP24x1_valid : certTwP24x1.base.validS certTwP24x1.s = true := by
  have h := certTwP24x1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTwP24x1_kind :
    certTwP24x1.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

/-- Period-2 oscillators invariant under the translation by `(4, 1)` have density at most `1/2`. -/
theorem period2_density_le_half_of_period_4x1 : DensBound2 (4, 1) (1 / 2) := by
  intro x hx hsx
  have h := GCert.period2_density_le_periodic certTwP24x1 certTwP24x1_valid certTwP24x1_sound rfl certTwP24x1_kind
    x hx hsx
  have hc : (certTwP24x1.base.c : ℝ) / certTwP24x1.base.den = 1 / 2 := by
    norm_num [certTwP24x1, certTwP24x1Base]
  simpa only [hc] using h
