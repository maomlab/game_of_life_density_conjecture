import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p0 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p5 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p6 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p7 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p8 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p9 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p10 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p11 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p12 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p13 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p14 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p15 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p16 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p17 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p18 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p19 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p20 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p21 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p22 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p23 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p24 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p25 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p26 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p27 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p28 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p29 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p30 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p31 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p32 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p33 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p34 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p35 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p36 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p37 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p38 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p39 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p40 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p41 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p42 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p43 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p44 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p45 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p46 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p47 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p48 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p49 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p50 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p51 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p52 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p53 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p54 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p55 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p56 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p57 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p58 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p59 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p60 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p61 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p62 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p63 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
