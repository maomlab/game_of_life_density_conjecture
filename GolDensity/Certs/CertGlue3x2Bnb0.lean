import GolDensity.General
import GolDensity.Certs.CertGlue3x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certGlue3x2`. -/

set_option maxHeartbeats 0 in
theorem certGlue3x2_p0 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p1 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p2 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p3 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p4 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p5 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p6 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p7 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p8 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p9 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p10 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p11 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p12 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p13 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p14 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p15 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, false, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p16 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p17 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p18 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p19 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p20 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p21 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p22 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p23 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p24 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p25 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p26 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p27 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p28 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p29 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p30 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p31 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, false, true, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p32 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p33 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p34 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p35 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p36 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p37 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p38 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p39 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p40 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p41 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p42 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p43 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p44 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p45 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p46 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p47 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, false, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p48 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p49 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p50 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p51 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p52 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p53 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p54 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p55 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p56 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p57 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p58 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p59 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p60 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p61 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p62 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p63 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, false, true, true, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel
