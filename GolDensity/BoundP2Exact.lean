import GolDensity.PerPhase
import GolDensity.BnB
import GolDensity.PhaseCounterexample
import GolDensity.Certs.CertP2Data
import GolDensity.Certs.CertP2Bnb0
import GolDensity.Certs.CertP2Bnb1
import GolDensity.Certs.CertP2Bnb2
import GolDensity.Certs.CertP2Bnb3
import GolDensity.Certs.CertP2Bnb4
import GolDensity.Certs.CertP2Bnb5
import GolDensity.Certs.CertP2Bnb6
import GolDensity.Certs.CertP2Bnb7

/-!
# The densest phase of a period-2 oscillator: exactly `8/15`

Elkies asked whether each phase of a period-2 oscillator has density at most `1/2`.
`PhaseCounterexample.lean` shows that phases of density `8/15` occur.  Here we prove the
matching upper bound, so `8/15` is the exact answer.

The certificate lives on a 21-cell window: the phase `x` on a 4×3 block and `life x` on its
central 3×3 block, with B3/S23 constraints in both directions (valid because `life (life x) = x`)
and spatial transfers along `e₁` and `e₂`.  Its constant is exactly `c / den = 8/15`; the rational
tables come from an active-set reconstruction of the LP optimum (`search/m5_exact.py`,
`search/p2exact_cert.py`).  The kernel check uses the branch-and-bound checker of
`GolDensity/BnB.lean`, split into 256 prefix lemmas.
-/

set_option maxRecDepth 100000

theorem certP2_static : certP2.checkStatic = true := by decide +kernel

theorem certP2_bnb : bdfs certP2.base.c certP2.base.W.length 0 certP2.mfactors = true := by
  show bdfs certP2.base.c (13 + 8) 0 certP2.mfactors = true
  refine bdfs_of_prefixes _ 13 8 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7
  exacts [certP2_p0, certP2_p1, certP2_p2, certP2_p3, certP2_p4, certP2_p5, certP2_p6, certP2_p7, certP2_p8, certP2_p9, certP2_p10, certP2_p11, certP2_p12, certP2_p13, certP2_p14, certP2_p15, certP2_p16, certP2_p17, certP2_p18, certP2_p19, certP2_p20, certP2_p21, certP2_p22, certP2_p23, certP2_p24, certP2_p25, certP2_p26, certP2_p27, certP2_p28, certP2_p29, certP2_p30, certP2_p31, certP2_p32, certP2_p33, certP2_p34, certP2_p35, certP2_p36, certP2_p37, certP2_p38, certP2_p39, certP2_p40, certP2_p41, certP2_p42, certP2_p43, certP2_p44, certP2_p45, certP2_p46, certP2_p47, certP2_p48, certP2_p49, certP2_p50, certP2_p51, certP2_p52, certP2_p53, certP2_p54, certP2_p55, certP2_p56, certP2_p57, certP2_p58, certP2_p59, certP2_p60, certP2_p61, certP2_p62, certP2_p63, certP2_p64, certP2_p65, certP2_p66, certP2_p67, certP2_p68, certP2_p69, certP2_p70, certP2_p71, certP2_p72, certP2_p73, certP2_p74, certP2_p75, certP2_p76, certP2_p77, certP2_p78, certP2_p79, certP2_p80, certP2_p81, certP2_p82, certP2_p83, certP2_p84, certP2_p85, certP2_p86, certP2_p87, certP2_p88, certP2_p89, certP2_p90, certP2_p91, certP2_p92, certP2_p93, certP2_p94, certP2_p95, certP2_p96, certP2_p97, certP2_p98, certP2_p99, certP2_p100, certP2_p101, certP2_p102, certP2_p103, certP2_p104, certP2_p105, certP2_p106, certP2_p107, certP2_p108, certP2_p109, certP2_p110, certP2_p111, certP2_p112, certP2_p113, certP2_p114, certP2_p115, certP2_p116, certP2_p117, certP2_p118, certP2_p119, certP2_p120, certP2_p121, certP2_p122, certP2_p123, certP2_p124, certP2_p125, certP2_p126, certP2_p127, certP2_p128, certP2_p129, certP2_p130, certP2_p131, certP2_p132, certP2_p133, certP2_p134, certP2_p135, certP2_p136, certP2_p137, certP2_p138, certP2_p139, certP2_p140, certP2_p141, certP2_p142, certP2_p143, certP2_p144, certP2_p145, certP2_p146, certP2_p147, certP2_p148, certP2_p149, certP2_p150, certP2_p151, certP2_p152, certP2_p153, certP2_p154, certP2_p155, certP2_p156, certP2_p157, certP2_p158, certP2_p159, certP2_p160, certP2_p161, certP2_p162, certP2_p163, certP2_p164, certP2_p165, certP2_p166, certP2_p167, certP2_p168, certP2_p169, certP2_p170, certP2_p171, certP2_p172, certP2_p173, certP2_p174, certP2_p175, certP2_p176, certP2_p177, certP2_p178, certP2_p179, certP2_p180, certP2_p181, certP2_p182, certP2_p183, certP2_p184, certP2_p185, certP2_p186, certP2_p187, certP2_p188, certP2_p189, certP2_p190, certP2_p191, certP2_p192, certP2_p193, certP2_p194, certP2_p195, certP2_p196, certP2_p197, certP2_p198, certP2_p199, certP2_p200, certP2_p201, certP2_p202, certP2_p203, certP2_p204, certP2_p205, certP2_p206, certP2_p207, certP2_p208, certP2_p209, certP2_p210, certP2_p211, certP2_p212, certP2_p213, certP2_p214, certP2_p215, certP2_p216, certP2_p217, certP2_p218, certP2_p219, certP2_p220, certP2_p221, certP2_p222, certP2_p223, certP2_p224, certP2_p225, certP2_p226, certP2_p227, certP2_p228, certP2_p229, certP2_p230, certP2_p231, certP2_p232, certP2_p233, certP2_p234, certP2_p235, certP2_p236, certP2_p237, certP2_p238, certP2_p239, certP2_p240, certP2_p241, certP2_p242, certP2_p243, certP2_p244, certP2_p245, certP2_p246, certP2_p247, certP2_p248, certP2_p249, certP2_p250, certP2_p251, certP2_p252, certP2_p253, certP2_p254, certP2_p255]

theorem certP2_sound : certP2.base.Sound := certP2.sound_bnb certP2_static certP2_bnb

theorem certP2_valid : certP2.base.valid = true := by
  have h := certP2_static
  simp only [DCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certP2_kinds :
    certP2.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

theorem certP2_spatial : certP2.base.terms.all (fun T => T.d.2.2 == 0) = true := by
  decide +kernel

/-- **Each phase of a period-2 oscillator has density at most `8/15`.** -/
theorem period2_phase_density_le_8_15 (x : Config) (hx : life (life x) = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 8 / 15 + ε := by
  have h := Cert.phase_density_le_p2 certP2.base certP2_valid certP2_sound certP2_kinds
    certP2_spatial x hx
  have hc : (certP2.base.c : ℝ) / certP2.base.den = 8 / 15 := by
    norm_num [certP2, certP2Base]
  simpa only [hc] using h

/-- **Elkies' single-phase question, answered exactly.**  `8/15` is the least upper bound for the
density of a single phase of a period-2 oscillator: it holds for every such phase, and no
smaller constant does. -/
theorem period2_phase_density_sup :
    (∀ x : Config, life (life x) = x → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 8 / 15 + ε) ∧
    ∀ c : ℝ, c < 8 / 15 → ¬ ∀ x : Config, life (life x) = x → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ c + ε :=
  ⟨period2_phase_density_le_8_15, period2_phase_density_not_le⟩
