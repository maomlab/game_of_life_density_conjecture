import GolDensity.General
import GolDensity.Certs.CertCylV3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certCylV3`. -/

set_option maxHeartbeats 0 in
theorem certCylV3_p48 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p49 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p50 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p51 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p52 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p53 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p54 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p55 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p56 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p57 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p58 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p59 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p60 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p61 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p62 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p63 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, true] certCylV3.mfactors) = true := by
  decide +kernel
