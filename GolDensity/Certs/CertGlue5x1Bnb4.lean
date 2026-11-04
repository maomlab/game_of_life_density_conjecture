import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–79 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p64 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p65 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p66 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p67 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p68 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p69 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p70 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p71 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p72 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p73 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p74 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p75 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p76 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p77 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p78 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p79 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
