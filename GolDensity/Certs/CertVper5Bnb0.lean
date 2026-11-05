import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p0 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p2 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p3 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p4 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p5 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p6 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p7 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p8 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p9 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p10 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p11 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p12 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p13 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p14 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p15 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p16 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p17 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p18 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p19 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p20 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p21 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p22 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p23 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p24 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p25 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p26 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p27 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p28 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p29 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p30 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p31 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p32 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p33 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p34 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p35 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p36 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p37 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p38 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p39 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p40 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p41 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p42 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p43 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p44 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p45 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p46 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p47 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p48 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p49 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p50 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p51 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p52 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p53 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p54 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p55 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p56 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p57 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p58 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p59 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p60 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p61 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p62 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p63 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
