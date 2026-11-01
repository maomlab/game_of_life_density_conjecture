import GolDensity.SpaceTime
import GolDensity.Certs.CertST1xm1x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certST1xm1x2`. -/

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p0 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p1 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p2 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p3 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p4 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p5 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p6 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p7 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p8 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p9 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p10 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p11 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p12 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p13 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p14 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p15 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, true] certST1xm1x2.mfactors) = true := by
  decide +kernel
