import GolDensity.Period2Forbid
import GolDensity.Certs.CertP2F43Data
import GolDensity.Certs.CertP2F43Bnb0
import GolDensity.Certs.CertP2F43Bnb1
import GolDensity.Certs.CertP2F43Bnb2
import GolDensity.Certs.CertP2F43Bnb3
import GolDensity.Certs.CertP2F43Bnb4
import GolDensity.Certs.CertP2F43Bnb5
import GolDensity.Certs.CertP2F43Bnb6
import GolDensity.Certs.CertP2F43Bnb7
import GolDensity.Certs.CertP2F43Bnb8
import GolDensity.Certs.CertP2F43Bnb9
import GolDensity.Certs.CertP2F43Bnb10
import GolDensity.Certs.CertP2F43Bnb11
import GolDensity.Certs.CertP2F43Bnb12
import GolDensity.Certs.CertP2F43Bnb13
import GolDensity.Certs.CertP2F43Bnb14
import GolDensity.Certs.CertP2F43Bnb15

/-!
# Period 2: the obstruction on the `4 × 3` pair window

The analogue of `GolDensity/Period2Forbid.lean` one size larger: on the `4 × 3` pair window
(value `88/171` for `4 × 3`), forbidding the mixed windows of the period-2 oscillators on the tori
`⟨(5,0),(2,5)⟩`, `⟨(5,0),(2,4)⟩`, `⟨(12,0),(5,2)⟩`, `⟨(14,0),(4,2)⟩` and `⟨(16,0),(7,2)⟩` brings the relaxation to exactly `1/2` (`search/p2_forbid.py`, exact rational certificate), so
every period-2 oscillator has density at most `1/2` plus `19` times the fraction of its
`4 × 3` pair windows that are forbidden (`search/p2forbid_cert.py`).
-/

open Finset

set_option maxRecDepth 100000

theorem certP2F43_static : certP2F43.checkStatic = true := by decide +kernel

theorem certP2F43_bnb : bdfs certP2F43.base.c certP2F43.base.W.length 0 certP2F43.mfactors = true := by
  show bdfs certP2F43.base.c (15 + 9) 0 certP2F43.mfactors = true
  refine bdfs_of_prefixes _ 15 9 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;> cases v8
  exacts [certP2F43_p0, certP2F43_p1, certP2F43_p2, certP2F43_p3, certP2F43_p4, certP2F43_p5, certP2F43_p6, certP2F43_p7, certP2F43_p8, certP2F43_p9, certP2F43_p10, certP2F43_p11, certP2F43_p12, certP2F43_p13, certP2F43_p14, certP2F43_p15, certP2F43_p16, certP2F43_p17, certP2F43_p18, certP2F43_p19, certP2F43_p20, certP2F43_p21, certP2F43_p22, certP2F43_p23, certP2F43_p24, certP2F43_p25, certP2F43_p26, certP2F43_p27, certP2F43_p28, certP2F43_p29, certP2F43_p30, certP2F43_p31, certP2F43_p32, certP2F43_p33, certP2F43_p34, certP2F43_p35, certP2F43_p36, certP2F43_p37, certP2F43_p38, certP2F43_p39, certP2F43_p40, certP2F43_p41, certP2F43_p42, certP2F43_p43, certP2F43_p44, certP2F43_p45, certP2F43_p46, certP2F43_p47, certP2F43_p48, certP2F43_p49, certP2F43_p50, certP2F43_p51, certP2F43_p52, certP2F43_p53, certP2F43_p54, certP2F43_p55, certP2F43_p56, certP2F43_p57, certP2F43_p58, certP2F43_p59, certP2F43_p60, certP2F43_p61, certP2F43_p62, certP2F43_p63, certP2F43_p64, certP2F43_p65, certP2F43_p66, certP2F43_p67, certP2F43_p68, certP2F43_p69, certP2F43_p70, certP2F43_p71, certP2F43_p72, certP2F43_p73, certP2F43_p74, certP2F43_p75, certP2F43_p76, certP2F43_p77, certP2F43_p78, certP2F43_p79, certP2F43_p80, certP2F43_p81, certP2F43_p82, certP2F43_p83, certP2F43_p84, certP2F43_p85, certP2F43_p86, certP2F43_p87, certP2F43_p88, certP2F43_p89, certP2F43_p90, certP2F43_p91, certP2F43_p92, certP2F43_p93, certP2F43_p94, certP2F43_p95, certP2F43_p96, certP2F43_p97, certP2F43_p98, certP2F43_p99, certP2F43_p100, certP2F43_p101, certP2F43_p102, certP2F43_p103, certP2F43_p104, certP2F43_p105, certP2F43_p106, certP2F43_p107, certP2F43_p108, certP2F43_p109, certP2F43_p110, certP2F43_p111, certP2F43_p112, certP2F43_p113, certP2F43_p114, certP2F43_p115, certP2F43_p116, certP2F43_p117, certP2F43_p118, certP2F43_p119, certP2F43_p120, certP2F43_p121, certP2F43_p122, certP2F43_p123, certP2F43_p124, certP2F43_p125, certP2F43_p126, certP2F43_p127, certP2F43_p128, certP2F43_p129, certP2F43_p130, certP2F43_p131, certP2F43_p132, certP2F43_p133, certP2F43_p134, certP2F43_p135, certP2F43_p136, certP2F43_p137, certP2F43_p138, certP2F43_p139, certP2F43_p140, certP2F43_p141, certP2F43_p142, certP2F43_p143, certP2F43_p144, certP2F43_p145, certP2F43_p146, certP2F43_p147, certP2F43_p148, certP2F43_p149, certP2F43_p150, certP2F43_p151, certP2F43_p152, certP2F43_p153, certP2F43_p154, certP2F43_p155, certP2F43_p156, certP2F43_p157, certP2F43_p158, certP2F43_p159, certP2F43_p160, certP2F43_p161, certP2F43_p162, certP2F43_p163, certP2F43_p164, certP2F43_p165, certP2F43_p166, certP2F43_p167, certP2F43_p168, certP2F43_p169, certP2F43_p170, certP2F43_p171, certP2F43_p172, certP2F43_p173, certP2F43_p174, certP2F43_p175, certP2F43_p176, certP2F43_p177, certP2F43_p178, certP2F43_p179, certP2F43_p180, certP2F43_p181, certP2F43_p182, certP2F43_p183, certP2F43_p184, certP2F43_p185, certP2F43_p186, certP2F43_p187, certP2F43_p188, certP2F43_p189, certP2F43_p190, certP2F43_p191, certP2F43_p192, certP2F43_p193, certP2F43_p194, certP2F43_p195, certP2F43_p196, certP2F43_p197, certP2F43_p198, certP2F43_p199, certP2F43_p200, certP2F43_p201, certP2F43_p202, certP2F43_p203, certP2F43_p204, certP2F43_p205, certP2F43_p206, certP2F43_p207, certP2F43_p208, certP2F43_p209, certP2F43_p210, certP2F43_p211, certP2F43_p212, certP2F43_p213, certP2F43_p214, certP2F43_p215, certP2F43_p216, certP2F43_p217, certP2F43_p218, certP2F43_p219, certP2F43_p220, certP2F43_p221, certP2F43_p222, certP2F43_p223, certP2F43_p224, certP2F43_p225, certP2F43_p226, certP2F43_p227, certP2F43_p228, certP2F43_p229, certP2F43_p230, certP2F43_p231, certP2F43_p232, certP2F43_p233, certP2F43_p234, certP2F43_p235, certP2F43_p236, certP2F43_p237, certP2F43_p238, certP2F43_p239, certP2F43_p240, certP2F43_p241, certP2F43_p242, certP2F43_p243, certP2F43_p244, certP2F43_p245, certP2F43_p246, certP2F43_p247, certP2F43_p248, certP2F43_p249, certP2F43_p250, certP2F43_p251, certP2F43_p252, certP2F43_p253, certP2F43_p254, certP2F43_p255, certP2F43_p256, certP2F43_p257, certP2F43_p258, certP2F43_p259, certP2F43_p260, certP2F43_p261, certP2F43_p262, certP2F43_p263, certP2F43_p264, certP2F43_p265, certP2F43_p266, certP2F43_p267, certP2F43_p268, certP2F43_p269, certP2F43_p270, certP2F43_p271, certP2F43_p272, certP2F43_p273, certP2F43_p274, certP2F43_p275, certP2F43_p276, certP2F43_p277, certP2F43_p278, certP2F43_p279, certP2F43_p280, certP2F43_p281, certP2F43_p282, certP2F43_p283, certP2F43_p284, certP2F43_p285, certP2F43_p286, certP2F43_p287, certP2F43_p288, certP2F43_p289, certP2F43_p290, certP2F43_p291, certP2F43_p292, certP2F43_p293, certP2F43_p294, certP2F43_p295, certP2F43_p296, certP2F43_p297, certP2F43_p298, certP2F43_p299, certP2F43_p300, certP2F43_p301, certP2F43_p302, certP2F43_p303, certP2F43_p304, certP2F43_p305, certP2F43_p306, certP2F43_p307, certP2F43_p308, certP2F43_p309, certP2F43_p310, certP2F43_p311, certP2F43_p312, certP2F43_p313, certP2F43_p314, certP2F43_p315, certP2F43_p316, certP2F43_p317, certP2F43_p318, certP2F43_p319, certP2F43_p320, certP2F43_p321, certP2F43_p322, certP2F43_p323, certP2F43_p324, certP2F43_p325, certP2F43_p326, certP2F43_p327, certP2F43_p328, certP2F43_p329, certP2F43_p330, certP2F43_p331, certP2F43_p332, certP2F43_p333, certP2F43_p334, certP2F43_p335, certP2F43_p336, certP2F43_p337, certP2F43_p338, certP2F43_p339, certP2F43_p340, certP2F43_p341, certP2F43_p342, certP2F43_p343, certP2F43_p344, certP2F43_p345, certP2F43_p346, certP2F43_p347, certP2F43_p348, certP2F43_p349, certP2F43_p350, certP2F43_p351, certP2F43_p352, certP2F43_p353, certP2F43_p354, certP2F43_p355, certP2F43_p356, certP2F43_p357, certP2F43_p358, certP2F43_p359, certP2F43_p360, certP2F43_p361, certP2F43_p362, certP2F43_p363, certP2F43_p364, certP2F43_p365, certP2F43_p366, certP2F43_p367, certP2F43_p368, certP2F43_p369, certP2F43_p370, certP2F43_p371, certP2F43_p372, certP2F43_p373, certP2F43_p374, certP2F43_p375, certP2F43_p376, certP2F43_p377, certP2F43_p378, certP2F43_p379, certP2F43_p380, certP2F43_p381, certP2F43_p382, certP2F43_p383, certP2F43_p384, certP2F43_p385, certP2F43_p386, certP2F43_p387, certP2F43_p388, certP2F43_p389, certP2F43_p390, certP2F43_p391, certP2F43_p392, certP2F43_p393, certP2F43_p394, certP2F43_p395, certP2F43_p396, certP2F43_p397, certP2F43_p398, certP2F43_p399, certP2F43_p400, certP2F43_p401, certP2F43_p402, certP2F43_p403, certP2F43_p404, certP2F43_p405, certP2F43_p406, certP2F43_p407, certP2F43_p408, certP2F43_p409, certP2F43_p410, certP2F43_p411, certP2F43_p412, certP2F43_p413, certP2F43_p414, certP2F43_p415, certP2F43_p416, certP2F43_p417, certP2F43_p418, certP2F43_p419, certP2F43_p420, certP2F43_p421, certP2F43_p422, certP2F43_p423, certP2F43_p424, certP2F43_p425, certP2F43_p426, certP2F43_p427, certP2F43_p428, certP2F43_p429, certP2F43_p430, certP2F43_p431, certP2F43_p432, certP2F43_p433, certP2F43_p434, certP2F43_p435, certP2F43_p436, certP2F43_p437, certP2F43_p438, certP2F43_p439, certP2F43_p440, certP2F43_p441, certP2F43_p442, certP2F43_p443, certP2F43_p444, certP2F43_p445, certP2F43_p446, certP2F43_p447, certP2F43_p448, certP2F43_p449, certP2F43_p450, certP2F43_p451, certP2F43_p452, certP2F43_p453, certP2F43_p454, certP2F43_p455, certP2F43_p456, certP2F43_p457, certP2F43_p458, certP2F43_p459, certP2F43_p460, certP2F43_p461, certP2F43_p462, certP2F43_p463, certP2F43_p464, certP2F43_p465, certP2F43_p466, certP2F43_p467, certP2F43_p468, certP2F43_p469, certP2F43_p470, certP2F43_p471, certP2F43_p472, certP2F43_p473, certP2F43_p474, certP2F43_p475, certP2F43_p476, certP2F43_p477, certP2F43_p478, certP2F43_p479, certP2F43_p480, certP2F43_p481, certP2F43_p482, certP2F43_p483, certP2F43_p484, certP2F43_p485, certP2F43_p486, certP2F43_p487, certP2F43_p488, certP2F43_p489, certP2F43_p490, certP2F43_p491, certP2F43_p492, certP2F43_p493, certP2F43_p494, certP2F43_p495, certP2F43_p496, certP2F43_p497, certP2F43_p498, certP2F43_p499, certP2F43_p500, certP2F43_p501, certP2F43_p502, certP2F43_p503, certP2F43_p504, certP2F43_p505, certP2F43_p506, certP2F43_p507, certP2F43_p508, certP2F43_p509, certP2F43_p510, certP2F43_p511]

theorem certP2F43_sound : certP2F43.Sound := certP2F43.sound certP2F43_static certP2F43_bnb

theorem certP2F43_valid : certP2F43.base.validS certP2F43.s = true := by
  have h := certP2F43_static
  simp only [GCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certP2F43_kind :
    certP2F43.base.cons.all (fun K => K.kind == .life || K.kind == .lifeBack) = true := by
  decide +kernel

theorem certP2F43_xtree_wf : certP2F43_xtree.wf 24 = true := by decide +kernel

theorem certP2F43_xtree_paths : ∀ p ∈ certP2F43_xtree.nzPaths, p ∈ p2forbidden43 := by decide +kernel

theorem certP2F43_xtree_min : certP2F43_xtree.minLeaf = -(19 * certP2F43.base.den : ℤ) := by
  decide +kernel

/-- The `4 × 3` pair window of `x` at position `v` and time `t`, in the order of the window of
`certP2F43`. -/
def p2win43 (x : Config) (v : ℤ × ℤ) (t : ℕ) : List Bool :=
  certP2F43.base.W.map (fun q => lift x 2 (q + (v.1, v.2, (t : ℤ))))

theorem certP2F43_extraVal (b : ℕ → Bool) :
    certP2F43.extraVal b = certP2F43_xtree.eval ((List.range 24).map b) := by
  simp [GCert.extraVal, certP2F43, Factor.val, List.range_succ]

theorem winPat_certP2F43 (z : Pt → Bool) :
    (List.range 24).map (winPat certP2F43.base.W z) = certP2F43.base.W.map z := by
  simp [winPat, certP2F43, certP2F43Base, List.range_succ]

/-- The fraction of forbidden `4 × 3` pair windows of `x` in `box v n`, over both phase orders. -/
noncomputable def p2forbFreq43 (x : Config) (v : ℤ × ℤ) (n : ℕ) : ℝ :=
  (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
    (if p2win43 x (v.1 + i, v.2 + j) t ∈ p2forbidden43 then (1 : ℝ) else 0)) / (2 * (n : ℝ) ^ 2)

/-- **Excess density of a period-2 oscillator needs the forbidden `4 × 3` windows.** -/
theorem period2_density_le_half_add_forbidden43 (x : Config) (hx : life^[2] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + 19 * p2forbFreq43 x v n + ε := by
  set M : ℝ := 19 * certP2F43.base.den
  let bad : Pt → ℝ := fun u =>
    if p2win43 x (u.1, u.2.1) (u.2.2 % 2).toNat ∈ p2forbidden43 then 1 else 0
  have hext : ∀ u : Pt, -(M * bad u) ≤
      (certP2F43.extraVal (winPat certP2F43.base.W (fun q => lift x 2 (q + u))) : ℝ) := by
    intro u
    obtain ⟨a, b, c⟩ := u
    rw [certP2F43_extraVal, winPat_certP2F43]
    have hw : certP2F43.base.W.map (fun q => lift x 2 (q + (a, b, c))) =
        p2win43 x (a, b) (c % 2).toNat := by
      unfold p2win43
      exact List.map_congr_left fun q _ => lift_two_mod x q a b c
    rw [hw]
    simp only [bad]
    split_ifs with hf
    · have h1 := VTree.minLeaf_le_eval certP2F43_xtree (p2win43 x (a, b) (c % 2).toNat)
      rw [certP2F43_xtree_min] at h1
      have h2 : (-(19 * certP2F43.base.den : ℤ) : ℝ) ≤
          (certP2F43_xtree.eval (p2win43 x (a, b) (c % 2).toNat) : ℝ) := by exact_mod_cast h1
      simp only [M]; push_cast at h2 ⊢; linarith
    · have hlen : (p2win43 x (a, b) (c % 2).toNat).length = 24 := by
        simp [p2win43, certP2F43, certP2F43Base]
      have h0 : certP2F43_xtree.eval (p2win43 x (a, b) (c % 2).toNat) = 0 := by
        by_contra hne
        exact hf (certP2F43_xtree_paths _ (VTree.mem_nzPaths _ 24 _ certP2F43_xtree_wf hlen hne))
      rw [h0]; simp
  have h := GCert.period2_density_le_add_bad certP2F43 certP2F43_valid certP2F43_sound rfl certP2F43_kind
    x hx M bad hext
  have hc : (certP2F43.base.c : ℝ) / certP2F43.base.den = 1 / 2 := by
    norm_num [certP2F43, certP2F43Base]
  have hM : M / certP2F43.base.den = 19 := by
    simp only [M]; field_simp [show (certP2F43.base.den : ℝ) ≠ 0 by norm_num [certP2F43, certP2F43Base]]
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have hB : (∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n, bad (v.1 + i, v.2 + j, (t : ℤ))) =
      ∑ t ∈ range 2, ∑ i ∈ range n, ∑ j ∈ range n,
        (if p2win43 x (v.1 + i, v.2 + j) t ∈ p2forbidden43 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have ht2 : (((t : ℤ) % 2).toNat) = t := by
      have := Finset.mem_range.1 ht; omega
    simp only [bad, ht2]
  have := hN n hn v
  rw [hc, hM, hB] at this
  simpa [p2forbFreq43] using this
