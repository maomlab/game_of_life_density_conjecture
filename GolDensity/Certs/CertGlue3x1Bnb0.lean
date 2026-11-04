import GolDensity.General
import GolDensity.Certs.CertGlue3x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certGlue3x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue3x1_p0 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p1 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p2 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p3 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p4 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p5 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p6 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p7 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p8 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p9 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p10 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p11 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p12 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p13 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p14 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p15 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, false, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p16 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p17 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p18 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p19 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p20 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p21 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p22 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p23 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p24 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p25 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p26 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p27 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p28 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p29 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p30 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p31 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, false, true, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p32 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p33 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p34 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p35 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p36 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p37 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p38 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p39 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p40 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p41 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p42 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p43 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p44 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p45 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p46 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p47 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, false, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p48 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p49 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p50 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p51 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p52 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p53 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p54 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p55 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p56 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p57 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p58 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p59 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p60 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p61 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p62 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p63 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, false, true, true, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel
