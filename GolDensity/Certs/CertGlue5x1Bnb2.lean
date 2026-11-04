import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p32 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p33 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p34 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p35 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p36 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p37 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p38 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p39 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p40 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p41 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p42 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p43 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p44 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p45 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p46 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p47 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
