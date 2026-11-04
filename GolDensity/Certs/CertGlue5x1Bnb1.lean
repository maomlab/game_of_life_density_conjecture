import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p16 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p17 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p18 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p19 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p20 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p21 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p22 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p23 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p24 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p25 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p26 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p27 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p28 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p29 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p30 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p31 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
