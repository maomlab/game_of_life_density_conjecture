import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 176–191 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p176 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p177 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p178 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p179 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p180 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p181 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p182 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p183 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p184 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p185 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p186 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p187 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p188 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p189 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p190 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p191 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
