import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p0 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p2 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p3 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p4 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p5 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p6 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p7 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p8 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p9 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p10 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p11 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p12 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p13 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p14 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p15 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p16 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p17 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p18 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p19 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p20 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p21 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p22 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p23 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p24 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p25 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p26 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p27 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p28 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p29 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p30 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p31 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p32 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p33 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p34 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p35 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p36 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p37 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p38 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p39 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p40 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p41 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p42 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p43 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p44 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p45 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p46 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p47 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p48 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p49 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p50 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p51 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p52 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p53 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p54 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p55 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p56 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p57 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p58 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p59 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p60 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p61 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p62 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p63 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
