import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p0 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p1 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p2 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p3 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p4 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p5 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p6 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p7 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p8 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p9 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p10 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p11 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p12 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p13 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p14 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p15 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
