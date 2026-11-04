import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 112–127 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p112 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p113 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p114 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p115 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p116 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p117 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p118 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p119 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p120 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p121 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p122 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p123 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p124 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p125 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p126 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p127 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
