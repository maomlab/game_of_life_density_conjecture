import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 208–223 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p208 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p209 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p210 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p211 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p212 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p213 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p214 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p215 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p216 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p217 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p218 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p219 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p220 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p221 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p222 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p223 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
