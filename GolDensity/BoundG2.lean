import GolDensity.Assembly
import GolDensity.BnB
import GolDensity.Certs.CertG2Data
import GolDensity.Certs.CertG2Bnb0
import GolDensity.Certs.CertG2Bnb1
import GolDensity.Certs.CertG2Bnb2
import GolDensity.Certs.CertG2Bnb3
import GolDensity.Certs.CertG2Bnb4
import GolDensity.Certs.CertG2Bnb5
import GolDensity.Certs.CertG2Bnb6
import GolDensity.Certs.CertG2Bnb7
import GolDensity.Certs.CertG2Bnb8
import GolDensity.Certs.CertG2Bnb9
import GolDensity.Certs.CertG2Bnb10
import GolDensity.Certs.CertG2Bnb11
import GolDensity.Certs.CertG2Bnb12
import GolDensity.Certs.CertG2Bnb13
import GolDensity.Certs.CertG2Bnb14
import GolDensity.Certs.CertG2Bnb15

/-!
# Oscillators have average density at most `51123/100000 = 0.51123`

The window has 25 cells: a 4×4 block at time `t = -1` and its central 3×3 block at time `t = 0`
(the origin is the centre of the upper block).  B3/S23 constraints run from the lower to the upper
layer, with partially visible neighbourhoods, and there are transfers along `e₁`, `e₂`, `e₃`.  The
LP value of this window is `0.5112272…` (HiGHS interior point; it is not a recognisable small
rational).  The interior-point tables, rounded to the grid `10⁻⁷`, give a certificate whose largest
left-hand side is `0.5112274`; we certify the constant `51123/100000` just above it
(`search/st_round.py`, exported by `search/p2exact_cert.py` with `CERT_KIND=st44`).  It is checked by
the branch-and-bound checker of `GolDensity/BnB.lean`, split into 512 prefix lemmas
(`Certs/CertG2Bnb*.lean`).
-/

set_option maxRecDepth 100000

theorem certG2_static : certG2.checkStatic = true := by decide +kernel

theorem certG2_bnb : bdfs certG2.base.c certG2.base.W.length 0 certG2.mfactors = true := by
  show bdfs certG2.base.c (16 + 9) 0 certG2.mfactors = true
  refine bdfs_of_prefixes _ 16 9 0 _ (fun l hl => ?_)
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  cases v0 <;> cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v7 <;> cases v8
  exacts [certG2_p0, certG2_p1, certG2_p2, certG2_p3, certG2_p4, certG2_p5, certG2_p6, certG2_p7, certG2_p8, certG2_p9, certG2_p10, certG2_p11, certG2_p12, certG2_p13, certG2_p14, certG2_p15, certG2_p16, certG2_p17, certG2_p18, certG2_p19, certG2_p20, certG2_p21, certG2_p22, certG2_p23, certG2_p24, certG2_p25, certG2_p26, certG2_p27, certG2_p28, certG2_p29, certG2_p30, certG2_p31, certG2_p32, certG2_p33, certG2_p34, certG2_p35, certG2_p36, certG2_p37, certG2_p38, certG2_p39, certG2_p40, certG2_p41, certG2_p42, certG2_p43, certG2_p44, certG2_p45, certG2_p46, certG2_p47, certG2_p48, certG2_p49, certG2_p50, certG2_p51, certG2_p52, certG2_p53, certG2_p54, certG2_p55, certG2_p56, certG2_p57, certG2_p58, certG2_p59, certG2_p60, certG2_p61, certG2_p62, certG2_p63, certG2_p64, certG2_p65, certG2_p66, certG2_p67, certG2_p68, certG2_p69, certG2_p70, certG2_p71, certG2_p72, certG2_p73, certG2_p74, certG2_p75, certG2_p76, certG2_p77, certG2_p78, certG2_p79, certG2_p80, certG2_p81, certG2_p82, certG2_p83, certG2_p84, certG2_p85, certG2_p86, certG2_p87, certG2_p88, certG2_p89, certG2_p90, certG2_p91, certG2_p92, certG2_p93, certG2_p94, certG2_p95, certG2_p96, certG2_p97, certG2_p98, certG2_p99, certG2_p100, certG2_p101, certG2_p102, certG2_p103, certG2_p104, certG2_p105, certG2_p106, certG2_p107, certG2_p108, certG2_p109, certG2_p110, certG2_p111, certG2_p112, certG2_p113, certG2_p114, certG2_p115, certG2_p116, certG2_p117, certG2_p118, certG2_p119, certG2_p120, certG2_p121, certG2_p122, certG2_p123, certG2_p124, certG2_p125, certG2_p126, certG2_p127, certG2_p128, certG2_p129, certG2_p130, certG2_p131, certG2_p132, certG2_p133, certG2_p134, certG2_p135, certG2_p136, certG2_p137, certG2_p138, certG2_p139, certG2_p140, certG2_p141, certG2_p142, certG2_p143, certG2_p144, certG2_p145, certG2_p146, certG2_p147, certG2_p148, certG2_p149, certG2_p150, certG2_p151, certG2_p152, certG2_p153, certG2_p154, certG2_p155, certG2_p156, certG2_p157, certG2_p158, certG2_p159, certG2_p160, certG2_p161, certG2_p162, certG2_p163, certG2_p164, certG2_p165, certG2_p166, certG2_p167, certG2_p168, certG2_p169, certG2_p170, certG2_p171, certG2_p172, certG2_p173, certG2_p174, certG2_p175, certG2_p176, certG2_p177, certG2_p178, certG2_p179, certG2_p180, certG2_p181, certG2_p182, certG2_p183, certG2_p184, certG2_p185, certG2_p186, certG2_p187, certG2_p188, certG2_p189, certG2_p190, certG2_p191, certG2_p192, certG2_p193, certG2_p194, certG2_p195, certG2_p196, certG2_p197, certG2_p198, certG2_p199, certG2_p200, certG2_p201, certG2_p202, certG2_p203, certG2_p204, certG2_p205, certG2_p206, certG2_p207, certG2_p208, certG2_p209, certG2_p210, certG2_p211, certG2_p212, certG2_p213, certG2_p214, certG2_p215, certG2_p216, certG2_p217, certG2_p218, certG2_p219, certG2_p220, certG2_p221, certG2_p222, certG2_p223, certG2_p224, certG2_p225, certG2_p226, certG2_p227, certG2_p228, certG2_p229, certG2_p230, certG2_p231, certG2_p232, certG2_p233, certG2_p234, certG2_p235, certG2_p236, certG2_p237, certG2_p238, certG2_p239, certG2_p240, certG2_p241, certG2_p242, certG2_p243, certG2_p244, certG2_p245, certG2_p246, certG2_p247, certG2_p248, certG2_p249, certG2_p250, certG2_p251, certG2_p252, certG2_p253, certG2_p254, certG2_p255, certG2_p256, certG2_p257, certG2_p258, certG2_p259, certG2_p260, certG2_p261, certG2_p262, certG2_p263, certG2_p264, certG2_p265, certG2_p266, certG2_p267, certG2_p268, certG2_p269, certG2_p270, certG2_p271, certG2_p272, certG2_p273, certG2_p274, certG2_p275, certG2_p276, certG2_p277, certG2_p278, certG2_p279, certG2_p280, certG2_p281, certG2_p282, certG2_p283, certG2_p284, certG2_p285, certG2_p286, certG2_p287, certG2_p288, certG2_p289, certG2_p290, certG2_p291, certG2_p292, certG2_p293, certG2_p294, certG2_p295, certG2_p296, certG2_p297, certG2_p298, certG2_p299, certG2_p300, certG2_p301, certG2_p302, certG2_p303, certG2_p304, certG2_p305, certG2_p306, certG2_p307, certG2_p308, certG2_p309, certG2_p310, certG2_p311, certG2_p312, certG2_p313, certG2_p314, certG2_p315, certG2_p316, certG2_p317, certG2_p318, certG2_p319, certG2_p320, certG2_p321, certG2_p322, certG2_p323, certG2_p324, certG2_p325, certG2_p326, certG2_p327, certG2_p328, certG2_p329, certG2_p330, certG2_p331, certG2_p332, certG2_p333, certG2_p334, certG2_p335, certG2_p336, certG2_p337, certG2_p338, certG2_p339, certG2_p340, certG2_p341, certG2_p342, certG2_p343, certG2_p344, certG2_p345, certG2_p346, certG2_p347, certG2_p348, certG2_p349, certG2_p350, certG2_p351, certG2_p352, certG2_p353, certG2_p354, certG2_p355, certG2_p356, certG2_p357, certG2_p358, certG2_p359, certG2_p360, certG2_p361, certG2_p362, certG2_p363, certG2_p364, certG2_p365, certG2_p366, certG2_p367, certG2_p368, certG2_p369, certG2_p370, certG2_p371, certG2_p372, certG2_p373, certG2_p374, certG2_p375, certG2_p376, certG2_p377, certG2_p378, certG2_p379, certG2_p380, certG2_p381, certG2_p382, certG2_p383, certG2_p384, certG2_p385, certG2_p386, certG2_p387, certG2_p388, certG2_p389, certG2_p390, certG2_p391, certG2_p392, certG2_p393, certG2_p394, certG2_p395, certG2_p396, certG2_p397, certG2_p398, certG2_p399, certG2_p400, certG2_p401, certG2_p402, certG2_p403, certG2_p404, certG2_p405, certG2_p406, certG2_p407, certG2_p408, certG2_p409, certG2_p410, certG2_p411, certG2_p412, certG2_p413, certG2_p414, certG2_p415, certG2_p416, certG2_p417, certG2_p418, certG2_p419, certG2_p420, certG2_p421, certG2_p422, certG2_p423, certG2_p424, certG2_p425, certG2_p426, certG2_p427, certG2_p428, certG2_p429, certG2_p430, certG2_p431, certG2_p432, certG2_p433, certG2_p434, certG2_p435, certG2_p436, certG2_p437, certG2_p438, certG2_p439, certG2_p440, certG2_p441, certG2_p442, certG2_p443, certG2_p444, certG2_p445, certG2_p446, certG2_p447, certG2_p448, certG2_p449, certG2_p450, certG2_p451, certG2_p452, certG2_p453, certG2_p454, certG2_p455, certG2_p456, certG2_p457, certG2_p458, certG2_p459, certG2_p460, certG2_p461, certG2_p462, certG2_p463, certG2_p464, certG2_p465, certG2_p466, certG2_p467, certG2_p468, certG2_p469, certG2_p470, certG2_p471, certG2_p472, certG2_p473, certG2_p474, certG2_p475, certG2_p476, certG2_p477, certG2_p478, certG2_p479, certG2_p480, certG2_p481, certG2_p482, certG2_p483, certG2_p484, certG2_p485, certG2_p486, certG2_p487, certG2_p488, certG2_p489, certG2_p490, certG2_p491, certG2_p492, certG2_p493, certG2_p494, certG2_p495, certG2_p496, certG2_p497, certG2_p498, certG2_p499, certG2_p500, certG2_p501, certG2_p502, certG2_p503, certG2_p504, certG2_p505, certG2_p506, certG2_p507, certG2_p508, certG2_p509, certG2_p510, certG2_p511]

theorem certG2_sound : certG2.base.Sound := certG2.sound_bnb certG2_static certG2_bnb

theorem certG2_valid : certG2.base.valid = true := by
  have h := certG2_static
  simp only [DCert.checkStatic, Bool.and_eq_true] at h
  exact h.1.1

theorem certG2_life : certG2.base.cons.all (fun K => K.kind == .life) = true := by
  decide +kernel

/-- **Oscillators have average density at most `51123/100000 = 0.51123`.** -/
theorem oscillator_density_le_51123 (p : ℕ) (hp : 0 < p) (x : Config)
    (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 51123 / 100000 + ε := by
  have h := Cert.oscillator_density_le certG2.base certG2_valid certG2_sound certG2_life p hp x hx
  have hc : (certG2.base.c : ℝ) / certG2.base.den = 51123 / 100000 := by
    norm_num [certG2, certG2Base]
  simpa only [hc] using h
