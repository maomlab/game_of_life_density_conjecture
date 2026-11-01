import GolDensity.SpaceTime
import GolDensity.Certs.CertSTm1xm1x1w44Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certSTm1xm1x1w44`. -/

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p0 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, false, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p1 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, false, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p2 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, false, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p3 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, false, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p4 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, true, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p5 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, true, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p6 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, true, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p7 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, true, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p8 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, false, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p9 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, false, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p10 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, false, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p11 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, false, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p12 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, true, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p13 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, true, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p14 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, true, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p15 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, true, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p16 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, false, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p17 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, false, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p18 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, false, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p19 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, false, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p20 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, true, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p21 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, true, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p22 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, true, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p23 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, true, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p24 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, false, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p25 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, false, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p26 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, false, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p27 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, false, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p28 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, true, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p29 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, true, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p30 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, true, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p31 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, true, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p32 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, false, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p33 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, false, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p34 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, false, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p35 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, false, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p36 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, true, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p37 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, true, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p38 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, true, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p39 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, true, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p40 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, false, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p41 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, false, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p42 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, false, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p43 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, false, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p44 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, true, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p45 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, true, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p46 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, true, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p47 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, true, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p48 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, false, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p49 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, false, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p50 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, false, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p51 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, false, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p52 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, true, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p53 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, true, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p54 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, true, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p55 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, true, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p56 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, false, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p57 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, false, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p58 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, false, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p59 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, false, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p60 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, true, false, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p61 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, true, false, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p62 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, true, true, false] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1w44_p63 : bdfs certSTm1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, true, true, true] certSTm1xm1x1w44.mfactors) = true := by
  decide +kernel
