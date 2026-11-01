import GolDensity.General
import GolDensity.Certs.CertCylV3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certCylV3`. -/

set_option maxHeartbeats 0 in
theorem certCylV3_p0 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p1 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p2 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p3 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p4 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p5 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p6 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p7 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p8 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p9 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p10 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p11 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p12 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p13 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p14 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p15 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, true] certCylV3.mfactors) = true := by
  decide +kernel
