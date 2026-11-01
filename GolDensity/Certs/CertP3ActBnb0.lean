import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p0 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p5 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p6 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p7 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p8 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p9 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p10 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p11 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p12 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p13 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p14 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p15 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p16 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p17 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p18 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p19 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p20 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p21 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p22 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p23 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p24 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p25 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p26 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p27 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p28 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p29 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p30 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p31 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p32 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p33 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p34 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p35 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p36 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p37 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p38 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p39 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p40 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p41 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p42 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p43 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p44 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p45 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p46 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p47 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p48 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p49 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p50 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p51 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p52 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p53 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p54 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p55 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p56 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p57 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p58 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p59 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p60 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p61 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p62 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p63 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
