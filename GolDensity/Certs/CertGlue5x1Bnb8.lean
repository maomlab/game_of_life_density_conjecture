import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–143 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p128 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p129 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p130 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p131 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p132 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p133 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p134 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p135 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p136 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p137 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p138 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p139 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p140 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p141 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p142 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p143 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
