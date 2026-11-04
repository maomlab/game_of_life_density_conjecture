import GolDensity.General
import GolDensity.Certs.CertGlue5x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 80–95 for `certGlue5x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue5x1_p80 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p81 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p82 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p83 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p84 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p85 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p86 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p87 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p88 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, false, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p89 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, false, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p90 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, false, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p91 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, false, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p92 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, true, false, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p93 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, true, false, true] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p94 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, true, true, false] certGlue5x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue5x1_p95 : bdfs certGlue5x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, true, true, true] certGlue5x1.mfactors) = true := by
  decide +kernel
