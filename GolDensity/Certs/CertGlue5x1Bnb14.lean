import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 224–239 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p224 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p225 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p226 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p227 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p228 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p229 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p230 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p231 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p232 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p233 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p234 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p235 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p236 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p237 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p238 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p239 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
