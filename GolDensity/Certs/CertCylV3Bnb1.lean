import GolDensity.General
import GolDensity.Certs.CertCylV3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certCylV3`. -/

set_option maxHeartbeats 0 in
theorem certCylV3_p16 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p17 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p18 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p19 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p20 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p21 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p22 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p23 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p24 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p25 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p26 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p27 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p28 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p29 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p30 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p31 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, true] certCylV3.mfactors) = true := by
  decide +kernel
