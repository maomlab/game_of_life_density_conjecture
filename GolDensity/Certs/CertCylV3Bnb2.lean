import GolDensity.General
import GolDensity.Certs.CertCylV3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certCylV3`. -/

set_option maxHeartbeats 0 in
theorem certCylV3_p32 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p33 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p34 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p35 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p36 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p37 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p38 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p39 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p40 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p41 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p42 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p43 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p44 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p45 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, true] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p46 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, false] certCylV3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV3_p47 : bdfs certCylV3.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, true] certCylV3.mfactors) = true := by
  decide +kernel
