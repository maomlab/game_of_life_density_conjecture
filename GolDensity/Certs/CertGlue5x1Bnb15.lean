import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 240–255 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p240 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p241 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p242 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p243 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p244 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p245 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p246 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p247 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p248 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p249 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p250 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p251 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p252 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p253 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p254 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p255 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
