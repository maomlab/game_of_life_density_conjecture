import GolDensity.SpaceTime
import GolDensity.Certs.CertSTm1xm1x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certSTm1xm1x2`. -/

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p0 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p1 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p2 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p3 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p4 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p5 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p6 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p7 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p8 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p9 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p10 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p11 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p12 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p13 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p14 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p15 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel
