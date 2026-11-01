import GolDensity.General
import GolDensity.Certs.CertTw1xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certTw1xm1`. -/

set_option maxHeartbeats 0 in
theorem certTw1xm1_p0 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, false, false, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p1 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, false, false, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p2 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, false, false, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p3 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, false, false, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p4 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, false, true, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p5 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, false, true, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p6 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, false, true, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p7 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, false, true, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p8 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, true, false, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p9 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, true, false, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p10 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, true, false, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p11 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, true, false, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p12 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, true, true, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p13 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, true, true, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p14 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, true, true, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p15 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, false, true, true, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p16 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, false, false, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p17 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, false, false, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p18 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, false, false, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p19 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, false, false, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p20 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, false, true, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p21 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, false, true, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p22 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, false, true, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p23 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, false, true, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p24 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, true, false, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p25 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, true, false, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p26 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, true, false, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p27 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, true, false, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p28 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, true, true, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p29 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, true, true, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p30 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, true, true, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p31 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [false, true, true, true, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p32 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, false, false, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p33 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, false, false, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p34 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, false, false, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p35 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, false, false, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p36 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, false, true, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p37 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, false, true, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p38 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, false, true, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p39 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, false, true, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p40 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, true, false, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p41 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, true, false, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p42 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, true, false, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p43 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, true, false, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p44 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, true, true, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p45 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, true, true, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p46 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, true, true, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p47 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, false, true, true, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p48 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, false, false, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p49 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, false, false, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p50 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, false, false, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p51 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, false, false, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p52 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, false, true, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p53 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, false, true, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p54 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, false, true, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p55 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, false, true, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p56 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, true, false, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p57 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, true, false, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p58 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, true, false, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p59 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, true, false, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p60 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, true, true, false, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p61 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, true, true, false, true] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p62 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, true, true, true, false] certTw1xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm1_p63 : bdfs certTw1xm1.base.c 8 6 (applyMPrefix 0 [true, true, true, true, true, true] certTw1xm1.mfactors) = true := by
  decide +kernel
