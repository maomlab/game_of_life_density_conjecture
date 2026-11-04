import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 192–207 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p192 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p193 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p194 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p195 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p196 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p197 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p198 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p199 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p200 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p201 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p202 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p203 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p204 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p205 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p206 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p207 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
