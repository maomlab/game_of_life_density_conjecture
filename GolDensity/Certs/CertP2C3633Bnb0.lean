import GolDensity.SpaceTime
import GolDensity.Certs.CertP2C3633Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–63 for `certP2C3633`. -/

set_option maxHeartbeats 0 in
theorem certP2C3633_p0 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p1 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p2 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p3 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, false, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p4 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p5 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p6 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p7 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false, true, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p8 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p9 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p10 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p11 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, false, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p12 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p13 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p14 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p15 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true, true, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p16 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p17 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p18 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p19 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, false, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p20 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p21 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p22 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p23 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false, true, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p24 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p25 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p26 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p27 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, false, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p28 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p29 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p30 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p31 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true, true, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p32 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p33 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p34 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p35 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, false, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p36 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p37 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p38 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p39 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false, true, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p40 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p41 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p42 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p43 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, false, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p44 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p45 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p46 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p47 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true, true, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p48 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p49 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p50 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p51 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, false, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p52 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p53 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p54 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p55 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false, true, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p56 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p57 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p58 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p59 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, false, true, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p60 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, false, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p61 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, false, true] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p62 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, true, false] certP2C3633.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2C3633_p63 : bdfs certP2C3633.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true, true, true, true] certP2C3633.mfactors) = true := by
  decide +kernel
