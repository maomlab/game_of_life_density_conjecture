import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 160–175 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p160 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p161 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p162 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p163 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p164 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p165 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p166 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p167 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p168 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p169 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p170 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p171 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p172 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p173 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p174 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p175 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
