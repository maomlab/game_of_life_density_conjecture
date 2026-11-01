import GolDensity.General
import GolDensity.Certs.CertCylH3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certCylH3`. -/

set_option maxHeartbeats 0 in
theorem certCylH3_p16 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p17 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p18 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p19 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p20 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p21 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p22 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p23 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p24 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p25 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p26 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p27 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p28 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p29 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p30 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p31 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, true] certCylH3.mfactors) = true := by
  decide +kernel
