import GolDensity.General
import GolDensity.Certs.CertTwP21x4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certTwP21x4`. -/

set_option maxHeartbeats 0 in
theorem certTwP21x4_p0 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, false, false, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p1 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, false, false, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p2 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, false, false, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p3 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, false, false, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p4 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, false, true, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p5 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, false, true, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p6 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, false, true, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p7 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, false, true, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p8 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, true, false, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p9 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, true, false, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p10 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, true, false, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p11 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, true, false, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p12 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, true, true, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p13 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, true, true, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p14 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, true, true, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p15 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [false, false, true, true, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel
