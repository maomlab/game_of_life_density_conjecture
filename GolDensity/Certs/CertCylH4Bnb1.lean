import GolDensity.General
import GolDensity.Certs.CertCylH4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certCylH4`. -/

set_option maxHeartbeats 0 in
theorem certCylH4_p16 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, false, false, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p17 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, false, false, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p18 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, false, false, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p19 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, false, false, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p20 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, false, true, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p21 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, false, true, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p22 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, false, true, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p23 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, false, true, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p24 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, true, false, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p25 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, true, false, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p26 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, true, false, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p27 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, true, false, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p28 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, true, true, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p29 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, true, true, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p30 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, true, true, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p31 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, true, true, true, true, true] certCylH4.mfactors) = true := by
  decide +kernel
