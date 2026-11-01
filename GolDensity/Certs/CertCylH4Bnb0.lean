import GolDensity.General
import GolDensity.Certs.CertCylH4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certCylH4`. -/

set_option maxHeartbeats 0 in
theorem certCylH4_p0 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, false, false, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p1 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, false, false, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p2 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, false, false, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p3 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, false, false, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p4 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, false, true, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p5 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, false, true, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p6 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, false, true, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p7 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, false, true, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p8 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, true, false, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p9 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, true, false, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p10 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, true, false, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p11 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, true, false, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p12 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, true, true, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p13 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, true, true, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p14 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, true, true, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p15 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [false, false, true, true, true, true] certCylH4.mfactors) = true := by
  decide +kernel
