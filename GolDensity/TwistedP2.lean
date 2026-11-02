import GolDensity.TwistedP2Core
import GolDensity.Certs.CertTwP25x1Data
import GolDensity.Certs.CertTwP25x1Bnb0
import GolDensity.Certs.CertTwP25x1Bnb1
import GolDensity.Certs.CertTwP25x1Bnb2
import GolDensity.Certs.CertTwP25x1Bnb3
import GolDensity.Certs.CertTwP25x1Bnb4
import GolDensity.Certs.CertTwP25x1Bnb5
import GolDensity.Certs.CertTwP25x1Bnb6
import GolDensity.Certs.CertTwP25x1Bnb7
import GolDensity.Certs.CertTwP25x1Bnb8
import GolDensity.Certs.CertTwP25x1Bnb9
import GolDensity.Certs.CertTwP25x1Bnb10
import GolDensity.Certs.CertTwP25x1Bnb11
import GolDensity.Certs.CertTwP25x1Bnb12
import GolDensity.Certs.CertTwP25x1Bnb13
import GolDensity.Certs.CertTwP25x1Bnb14
import GolDensity.Certs.CertTwP25x1Bnb15

/-!
# Period-2 oscillators invariant under the twisted translations `(±5, ±1)`, `(±1, ±5)`

Beyond `oscillator_density_le_half_of_short_period17` (`|s|² ≤ 17`, every period).  For period 2
the twisted window of `search/twist.py` (two generations of the representatives with `|d| ≤ D`)
also carries `lifeBack` constraints (`period2=True`).  A configuration invariant under `(S, 1)` is
determined by one row, on which Life acts as a one-dimensional rule of radius `S + 1`; with
`D = S + 1` the transfer along `e` is a table on the de Bruijn states of that rule, and the
heaviest-walk potential of the window's transfer graph (weights: live cells at the centre over both
generations minus `1`) is an exact certificate with value `1/2`, found without linear programming
(`search/gcert_export.py twist2 S 1 1/2 ... S+1 pot`).  The grid symmetries of
`GolDensity/Symmetry.lean` carry it to the other vectors of the same length.
-/

open Finset

set_option maxRecDepth 100000

theorem certTwP25x1_static : certTwP25x1.checkStatic = true := by decide +kernel

theorem certTwP25x1_bnb : bdfs certTwP25x1.base.c certTwP25x1.base.W.length 0 certTwP25x1.mfactors = true := by
  show bdfs certTwP25x1.base.c (18 + 8) 0 certTwP25x1.mfactors = true
  refine bdfs_of_prefixes _ 18 8 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7
  exacts [certTwP25x1_p0, certTwP25x1_p1, certTwP25x1_p2, certTwP25x1_p3, certTwP25x1_p4, certTwP25x1_p5, certTwP25x1_p6, certTwP25x1_p7, certTwP25x1_p8, certTwP25x1_p9, certTwP25x1_p10, certTwP25x1_p11, certTwP25x1_p12, certTwP25x1_p13, certTwP25x1_p14, certTwP25x1_p15, certTwP25x1_p16, certTwP25x1_p17, certTwP25x1_p18, certTwP25x1_p19, certTwP25x1_p20, certTwP25x1_p21, certTwP25x1_p22, certTwP25x1_p23, certTwP25x1_p24, certTwP25x1_p25, certTwP25x1_p26, certTwP25x1_p27, certTwP25x1_p28, certTwP25x1_p29, certTwP25x1_p30, certTwP25x1_p31, certTwP25x1_p32, certTwP25x1_p33, certTwP25x1_p34, certTwP25x1_p35, certTwP25x1_p36, certTwP25x1_p37, certTwP25x1_p38, certTwP25x1_p39, certTwP25x1_p40, certTwP25x1_p41, certTwP25x1_p42, certTwP25x1_p43, certTwP25x1_p44, certTwP25x1_p45, certTwP25x1_p46, certTwP25x1_p47, certTwP25x1_p48, certTwP25x1_p49, certTwP25x1_p50, certTwP25x1_p51, certTwP25x1_p52, certTwP25x1_p53, certTwP25x1_p54, certTwP25x1_p55, certTwP25x1_p56, certTwP25x1_p57, certTwP25x1_p58, certTwP25x1_p59, certTwP25x1_p60, certTwP25x1_p61, certTwP25x1_p62, certTwP25x1_p63, certTwP25x1_p64, certTwP25x1_p65, certTwP25x1_p66, certTwP25x1_p67, certTwP25x1_p68, certTwP25x1_p69, certTwP25x1_p70, certTwP25x1_p71, certTwP25x1_p72, certTwP25x1_p73, certTwP25x1_p74, certTwP25x1_p75, certTwP25x1_p76, certTwP25x1_p77, certTwP25x1_p78, certTwP25x1_p79, certTwP25x1_p80, certTwP25x1_p81, certTwP25x1_p82, certTwP25x1_p83, certTwP25x1_p84, certTwP25x1_p85, certTwP25x1_p86, certTwP25x1_p87, certTwP25x1_p88, certTwP25x1_p89, certTwP25x1_p90, certTwP25x1_p91, certTwP25x1_p92, certTwP25x1_p93, certTwP25x1_p94, certTwP25x1_p95, certTwP25x1_p96, certTwP25x1_p97, certTwP25x1_p98, certTwP25x1_p99, certTwP25x1_p100, certTwP25x1_p101, certTwP25x1_p102, certTwP25x1_p103, certTwP25x1_p104, certTwP25x1_p105, certTwP25x1_p106, certTwP25x1_p107, certTwP25x1_p108, certTwP25x1_p109, certTwP25x1_p110, certTwP25x1_p111, certTwP25x1_p112, certTwP25x1_p113, certTwP25x1_p114, certTwP25x1_p115, certTwP25x1_p116, certTwP25x1_p117, certTwP25x1_p118, certTwP25x1_p119, certTwP25x1_p120, certTwP25x1_p121, certTwP25x1_p122, certTwP25x1_p123, certTwP25x1_p124, certTwP25x1_p125, certTwP25x1_p126, certTwP25x1_p127, certTwP25x1_p128, certTwP25x1_p129, certTwP25x1_p130, certTwP25x1_p131, certTwP25x1_p132, certTwP25x1_p133, certTwP25x1_p134, certTwP25x1_p135, certTwP25x1_p136, certTwP25x1_p137, certTwP25x1_p138, certTwP25x1_p139, certTwP25x1_p140, certTwP25x1_p141, certTwP25x1_p142, certTwP25x1_p143, certTwP25x1_p144, certTwP25x1_p145, certTwP25x1_p146, certTwP25x1_p147, certTwP25x1_p148, certTwP25x1_p149, certTwP25x1_p150, certTwP25x1_p151, certTwP25x1_p152, certTwP25x1_p153, certTwP25x1_p154, certTwP25x1_p155, certTwP25x1_p156, certTwP25x1_p157, certTwP25x1_p158, certTwP25x1_p159, certTwP25x1_p160, certTwP25x1_p161, certTwP25x1_p162, certTwP25x1_p163, certTwP25x1_p164, certTwP25x1_p165, certTwP25x1_p166, certTwP25x1_p167, certTwP25x1_p168, certTwP25x1_p169, certTwP25x1_p170, certTwP25x1_p171, certTwP25x1_p172, certTwP25x1_p173, certTwP25x1_p174, certTwP25x1_p175, certTwP25x1_p176, certTwP25x1_p177, certTwP25x1_p178, certTwP25x1_p179, certTwP25x1_p180, certTwP25x1_p181, certTwP25x1_p182, certTwP25x1_p183, certTwP25x1_p184, certTwP25x1_p185, certTwP25x1_p186, certTwP25x1_p187, certTwP25x1_p188, certTwP25x1_p189, certTwP25x1_p190, certTwP25x1_p191, certTwP25x1_p192, certTwP25x1_p193, certTwP25x1_p194, certTwP25x1_p195, certTwP25x1_p196, certTwP25x1_p197, certTwP25x1_p198, certTwP25x1_p199, certTwP25x1_p200, certTwP25x1_p201, certTwP25x1_p202, certTwP25x1_p203, certTwP25x1_p204, certTwP25x1_p205, certTwP25x1_p206, certTwP25x1_p207, certTwP25x1_p208, certTwP25x1_p209, certTwP25x1_p210, certTwP25x1_p211, certTwP25x1_p212, certTwP25x1_p213, certTwP25x1_p214, certTwP25x1_p215, certTwP25x1_p216, certTwP25x1_p217, certTwP25x1_p218, certTwP25x1_p219, certTwP25x1_p220, certTwP25x1_p221, certTwP25x1_p222, certTwP25x1_p223, certTwP25x1_p224, certTwP25x1_p225, certTwP25x1_p226, certTwP25x1_p227, certTwP25x1_p228, certTwP25x1_p229, certTwP25x1_p230, certTwP25x1_p231, certTwP25x1_p232, certTwP25x1_p233, certTwP25x1_p234, certTwP25x1_p235, certTwP25x1_p236, certTwP25x1_p237, certTwP25x1_p238, certTwP25x1_p239, certTwP25x1_p240, certTwP25x1_p241, certTwP25x1_p242, certTwP25x1_p243, certTwP25x1_p244, certTwP25x1_p245, certTwP25x1_p246, certTwP25x1_p247, certTwP25x1_p248, certTwP25x1_p249, certTwP25x1_p250, certTwP25x1_p251, certTwP25x1_p252, certTwP25x1_p253, certTwP25x1_p254, certTwP25x1_p255]

theorem certTwP25x1_sound : certTwP25x1.Sound := certTwP25x1.sound certTwP25x1_static certTwP25x1_bnb

theorem certTwP25x1_valid : certTwP25x1.base.validS certTwP25x1.s = true := by
  have h := certTwP25x1_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certTwP25x1_kind :
    certTwP25x1.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

/-- Period-2 oscillators invariant under the translation by `(5, 1)` have density at most `1/2`. -/
theorem period2_density_le_half_of_period_5x1 : DensBound2 (5, 1) (1 / 2) := by
  intro x hx hsx
  have h := GCert.period2_density_le_periodic certTwP25x1 certTwP25x1_valid certTwP25x1_sound rfl certTwP25x1_kind
    x hx hsx
  have hc : (certTwP25x1.base.c : ℝ) / certTwP25x1.base.den = 1 / 2 := by
    norm_num [certTwP25x1, certTwP25x1Base]
  simpa only [hc] using h

/-- **Period-2 oscillators with a period vector of squared length `26`.**  Every period-2
oscillator invariant under a translation `s` with `s.1² + s.2² = 26` (the vectors `(±5, ±1)`
and `(±1, ±5)`) has density at most `1/2`: the certificate for `(5, 1)` and the grid
symmetries. -/
theorem period2_density_le_half_of_period_sq26 (s : ℤ × ℤ) (hs : s.1 ^ 2 + s.2 ^ 2 = 26) :
    DensBound2 s (1 / 2) := by
  obtain ⟨a, b⟩ := s
  simp only at hs
  have ha : -5 ≤ a ∧ a ≤ 5 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 6), sq_nonneg (a - 6)]
  have hb : -5 ≤ b ∧ b ≤ 5 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b + 6), sq_nonneg (b - 6)]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have h1 : DensBound2 (5, 1) (1 / 2) := period2_density_le_half_of_period_5x1
  have h2 : DensBound2 (5, -1) (1 / 2) := by simpa [flipY] using h1.flipY
  have h3 : DensBound2 (1, 5) (1 / 2) := by simpa [swapXY] using h1.swapXY
  have h4 : DensBound2 (1, -5) (1 / 2) := by simpa [flipY, swapXY] using h1.flipY.swapXY.neg
  interval_cases a <;> interval_cases b <;>
    first
    | (norm_num at hs; done)
    | exact h1 | exact h2 | exact h3 | exact h4
    | exact h1.neg | exact h2.neg | exact h3.neg | exact h4.neg
