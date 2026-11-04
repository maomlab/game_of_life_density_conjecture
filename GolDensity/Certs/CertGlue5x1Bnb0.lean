import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p0 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p1 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p2 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p3 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p4 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p5 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p6 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p7 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p8 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p9 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p10 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p11 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p12 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p13 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p14 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p15 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, false, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
