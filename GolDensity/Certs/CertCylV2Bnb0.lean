import GolDensity.General
import GolDensity.Certs.CertCylV2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certCylV2`. -/

set_option maxHeartbeats 0 in
theorem certCylV2_p0 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, false, false, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p1 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, false, false, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p2 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, false, false, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p3 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, false, false, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p4 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, false, true, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p5 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, false, true, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p6 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, false, true, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p7 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, false, true, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p8 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, true, false, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p9 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, true, false, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p10 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, true, false, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p11 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, true, false, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p12 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, true, true, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p13 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, true, true, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p14 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, true, true, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p15 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, false, true, true, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p16 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, false, false, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p17 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, false, false, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p18 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, false, false, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p19 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, false, false, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p20 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, false, true, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p21 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, false, true, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p22 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, false, true, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p23 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, false, true, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p24 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, true, false, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p25 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, true, false, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p26 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, true, false, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p27 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, true, false, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p28 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, true, true, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p29 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, true, true, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p30 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, true, true, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p31 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [false, true, true, true, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p32 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, false, false, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p33 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, false, false, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p34 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, false, false, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p35 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, false, false, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p36 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, false, true, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p37 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, false, true, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p38 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, false, true, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p39 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, false, true, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p40 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, true, false, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p41 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, true, false, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p42 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, true, false, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p43 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, true, false, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p44 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, true, true, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p45 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, true, true, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p46 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, true, true, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p47 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, false, true, true, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p48 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, false, false, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p49 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, false, false, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p50 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, false, false, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p51 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, false, false, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p52 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, false, true, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p53 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, false, true, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p54 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, false, true, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p55 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, false, true, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p56 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, true, false, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p57 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, true, false, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p58 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, true, false, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p59 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, true, false, true, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p60 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, true, true, false, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p61 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, true, true, false, true] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p62 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, true, true, true, false] certCylV2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV2_p63 : bdfs certCylV2.base.c 6 6 (applyMPrefix 0 [true, true, true, true, true, true] certCylV2.mfactors) = true := by
  decide +kernel
