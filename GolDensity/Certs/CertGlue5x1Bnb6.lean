import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 96–111 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p96 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p97 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p98 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p99 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p100 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p101 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p102 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p103 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p104 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p105 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p106 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p107 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p108 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p109 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p110 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p111 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
