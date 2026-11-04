import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p48 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p49 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p50 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p51 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p52 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p53 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p54 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p55 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p56 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p57 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p58 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p59 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p60 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p61 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p62 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p63 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
