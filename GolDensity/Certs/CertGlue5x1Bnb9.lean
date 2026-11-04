import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 144–159 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p144 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p145 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p146 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p147 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p148 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p149 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p150 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p151 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p152 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p153 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p154 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p155 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p156 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p157 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p158 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p159 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
