import GolDensity.Assembly
import GolDensity.BnB
import GolDensity.Certs.CertGData
import GolDensity.Certs.CertGBnb0
import GolDensity.Certs.CertGBnb1
import GolDensity.Certs.CertGBnb2
import GolDensity.Certs.CertGBnb3
import GolDensity.Certs.CertGBnb4
import GolDensity.Certs.CertGBnb5
import GolDensity.Certs.CertGBnb6
import GolDensity.Certs.CertGBnb7

/-!
# Oscillators have average density at most `88/171`

The window has 21 cells: a 4×3 block at time `t = -1` and its central 3×3 block at time `t = 0`
(the origin is the centre of the upper block).  B3/S23 constraints run from the lower to the upper
layer, with partially visible neighbourhoods, and there are transfers along `e₁`, `e₂`, `e₃`.  The
LP value of this window is `88/171 ≈ 0.514620`, below the `16/31` of the 3×3×2 window.  An exact
rational optimal solution (denominator `1.71·10⁷`, reconstructed from the 256 tight rows of an
interior-point solution by `search/st_exact.py`) gives a certificate with `c / den = 88/171`
exactly.  It is checked by the branch-and-bound checker of `GolDensity/BnB.lean`, split into 256
prefix lemmas (`Certs/CertGBnb*.lean`).
-/

set_option maxRecDepth 100000

theorem certG_static : certG.checkStatic = true := by decide +kernel

theorem certG_bnb : bdfs certG.base.c certG.base.W.length 0 certG.mfactors = true := by
  show bdfs certG.base.c (13 + 8) 0 certG.mfactors = true
  refine bdfs_of_prefixes _ 13 8 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7
  exacts [certG_p0, certG_p1, certG_p2, certG_p3, certG_p4, certG_p5, certG_p6, certG_p7, certG_p8, certG_p9, certG_p10, certG_p11, certG_p12, certG_p13, certG_p14, certG_p15, certG_p16, certG_p17, certG_p18, certG_p19, certG_p20, certG_p21, certG_p22, certG_p23, certG_p24, certG_p25, certG_p26, certG_p27, certG_p28, certG_p29, certG_p30, certG_p31, certG_p32, certG_p33, certG_p34, certG_p35, certG_p36, certG_p37, certG_p38, certG_p39, certG_p40, certG_p41, certG_p42, certG_p43, certG_p44, certG_p45, certG_p46, certG_p47, certG_p48, certG_p49, certG_p50, certG_p51, certG_p52, certG_p53, certG_p54, certG_p55, certG_p56, certG_p57, certG_p58, certG_p59, certG_p60, certG_p61, certG_p62, certG_p63, certG_p64, certG_p65, certG_p66, certG_p67, certG_p68, certG_p69, certG_p70, certG_p71, certG_p72, certG_p73, certG_p74, certG_p75, certG_p76, certG_p77, certG_p78, certG_p79, certG_p80, certG_p81, certG_p82, certG_p83, certG_p84, certG_p85, certG_p86, certG_p87, certG_p88, certG_p89, certG_p90, certG_p91, certG_p92, certG_p93, certG_p94, certG_p95, certG_p96, certG_p97, certG_p98, certG_p99, certG_p100, certG_p101, certG_p102, certG_p103, certG_p104, certG_p105, certG_p106, certG_p107, certG_p108, certG_p109, certG_p110, certG_p111, certG_p112, certG_p113, certG_p114, certG_p115, certG_p116, certG_p117, certG_p118, certG_p119, certG_p120, certG_p121, certG_p122, certG_p123, certG_p124, certG_p125, certG_p126, certG_p127, certG_p128, certG_p129, certG_p130, certG_p131, certG_p132, certG_p133, certG_p134, certG_p135, certG_p136, certG_p137, certG_p138, certG_p139, certG_p140, certG_p141, certG_p142, certG_p143, certG_p144, certG_p145, certG_p146, certG_p147, certG_p148, certG_p149, certG_p150, certG_p151, certG_p152, certG_p153, certG_p154, certG_p155, certG_p156, certG_p157, certG_p158, certG_p159, certG_p160, certG_p161, certG_p162, certG_p163, certG_p164, certG_p165, certG_p166, certG_p167, certG_p168, certG_p169, certG_p170, certG_p171, certG_p172, certG_p173, certG_p174, certG_p175, certG_p176, certG_p177, certG_p178, certG_p179, certG_p180, certG_p181, certG_p182, certG_p183, certG_p184, certG_p185, certG_p186, certG_p187, certG_p188, certG_p189, certG_p190, certG_p191, certG_p192, certG_p193, certG_p194, certG_p195, certG_p196, certG_p197, certG_p198, certG_p199, certG_p200, certG_p201, certG_p202, certG_p203, certG_p204, certG_p205, certG_p206, certG_p207, certG_p208, certG_p209, certG_p210, certG_p211, certG_p212, certG_p213, certG_p214, certG_p215, certG_p216, certG_p217, certG_p218, certG_p219, certG_p220, certG_p221, certG_p222, certG_p223, certG_p224, certG_p225, certG_p226, certG_p227, certG_p228, certG_p229, certG_p230, certG_p231, certG_p232, certG_p233, certG_p234, certG_p235, certG_p236, certG_p237, certG_p238, certG_p239, certG_p240, certG_p241, certG_p242, certG_p243, certG_p244, certG_p245, certG_p246, certG_p247, certG_p248, certG_p249, certG_p250, certG_p251, certG_p252, certG_p253, certG_p254, certG_p255]

theorem certG_sound : certG.base.Sound := certG.sound_bnb certG_static certG_bnb

theorem certG_valid : certG.base.valid = true := by
  have h := certG_static
  simp only [DCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certG_life : certG.base.cons.all (fun K => K.kind == .life) = true := by
  decide +kernel

/-- **Oscillators have average density at most `88/171 ≈ 0.514620`.** -/
theorem oscillator_density_le_88_171 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 88 / 171 + ε := by
  have h := Cert.oscillator_density_le certG.base certG_valid certG_sound certG_life p hp x hx
  have hc : (certG.base.c : ℝ) / certG.base.den = 88 / 171 := by
    norm_num [certG, certGBase]
  simpa only [hc] using h
