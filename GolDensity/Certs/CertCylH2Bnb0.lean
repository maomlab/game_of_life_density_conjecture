import GolDensity.General
import GolDensity.Certs.CertCylH2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certCylH2`. -/

set_option maxHeartbeats 0 in
theorem certCylH2_p0 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, false, false, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p1 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, false, false, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p2 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, false, false, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p3 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, false, false, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p4 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, false, true, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p5 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, false, true, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p6 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, false, true, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p7 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, false, true, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p8 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, true, false, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p9 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, true, false, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p10 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, true, false, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p11 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, true, false, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p12 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, true, true, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p13 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, true, true, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p14 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, true, true, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p15 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, false, true, true, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p16 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, false, false, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p17 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, false, false, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p18 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, false, false, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p19 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, false, false, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p20 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, false, true, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p21 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, false, true, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p22 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, false, true, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p23 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, false, true, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p24 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, true, false, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p25 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, true, false, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p26 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, true, false, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p27 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, true, false, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p28 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, true, true, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p29 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, true, true, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p30 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, true, true, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p31 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [false, true, true, true, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p32 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, false, false, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p33 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, false, false, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p34 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, false, false, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p35 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, false, false, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p36 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, false, true, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p37 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, false, true, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p38 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, false, true, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p39 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, false, true, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p40 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, true, false, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p41 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, true, false, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p42 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, true, false, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p43 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, true, false, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p44 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, true, true, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p45 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, true, true, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p46 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, true, true, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p47 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, false, true, true, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p48 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, false, false, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p49 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, false, false, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p50 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, false, false, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p51 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, false, false, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p52 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, false, true, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p53 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, false, true, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p54 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, false, true, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p55 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, false, true, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p56 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, true, false, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p57 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, true, false, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p58 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, true, false, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p59 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, true, false, true, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p60 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, true, true, false, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p61 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, true, true, false, true] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p62 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, true, true, true, false] certCylH2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH2_p63 : bdfs certCylH2.base.c 6 6 (applyMPrefix 0 [true, true, true, true, true, true] certCylH2.mfactors) = true := by
  decide +kernel
