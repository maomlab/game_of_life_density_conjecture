import GolDensity.General
import GolDensity.Certs.CertTwP24xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certTwP24xm1`. -/

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p0 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, false, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p1 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, false, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p2 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, false, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p3 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, false, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p4 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, true, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p5 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, true, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p6 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, true, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p7 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, true, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p8 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, false, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p9 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, false, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p10 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, false, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p11 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, false, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p12 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, true, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p13 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, true, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p14 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, true, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p15 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, true, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel
