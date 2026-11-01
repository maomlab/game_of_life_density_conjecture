import GolDensity.SpaceTime
import GolDensity.Certs.CertST1xm1x1w44Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certST1xm1x1w44`. -/

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p0 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, false, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p1 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, false, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p2 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, false, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p3 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, false, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p4 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, true, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p5 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, true, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p6 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, true, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p7 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, false, true, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p8 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, false, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p9 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, false, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p10 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, false, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p11 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, false, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p12 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, true, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p13 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, true, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p14 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, true, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p15 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, false, true, true, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p16 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, false, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p17 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, false, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p18 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, false, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p19 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, false, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p20 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, true, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p21 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, true, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p22 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, true, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p23 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, false, true, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p24 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, false, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p25 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, false, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p26 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, false, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p27 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, false, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p28 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, true, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p29 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, true, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p30 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, true, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p31 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [false, true, true, true, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p32 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, false, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p33 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, false, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p34 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, false, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p35 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, false, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p36 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, true, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p37 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, true, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p38 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, true, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p39 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, false, true, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p40 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, false, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p41 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, false, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p42 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, false, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p43 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, false, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p44 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, true, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p45 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, true, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p46 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, true, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p47 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, false, true, true, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p48 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, false, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p49 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, false, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p50 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, false, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p51 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, false, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p52 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, true, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p53 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, true, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p54 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, true, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p55 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, false, true, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p56 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, false, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p57 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, false, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p58 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, false, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p59 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, false, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p60 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, true, false, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p61 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, true, false, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p62 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, true, true, false] certST1xm1x1w44.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x1w44_p63 : bdfs certST1xm1x1w44.base.c 10 6 (applyMPrefix 0 [true, true, true, true, true, true] certST1xm1x1w44.mfactors) = true := by
  decide +kernel
