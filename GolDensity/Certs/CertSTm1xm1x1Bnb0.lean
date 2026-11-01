import GolDensity.SpaceTime
import GolDensity.Certs.CertSTm1xm1x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–31 for `certSTm1xm1x1`. -/

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p0 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, false, false, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p1 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, false, false, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p2 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, false, true, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p3 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, false, true, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p4 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, true, false, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p5 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, true, false, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p6 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, true, true, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p7 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, true, true, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p8 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, false, false, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p9 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, false, false, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p10 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, false, true, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p11 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, false, true, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p12 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, true, false, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p13 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, true, false, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p14 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, true, true, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p15 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, true, true, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p16 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, false, false, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p17 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, false, false, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p18 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, false, true, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p19 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, false, true, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p20 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, true, false, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p21 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, true, false, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p22 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, true, true, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p23 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, true, true, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p24 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, false, false, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p25 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, false, false, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p26 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, false, true, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p27 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, false, true, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p28 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, true, false, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p29 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, true, false, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p30 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, true, true, false] certSTm1xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x1_p31 : bdfs certSTm1xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, true, true, true] certSTm1xm1x1.mfactors) = true := by
  decide +kernel
