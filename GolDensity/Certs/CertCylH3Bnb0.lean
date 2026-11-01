import GolDensity.General
import GolDensity.Certs.CertCylH3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certCylH3`. -/

set_option maxHeartbeats 0 in
theorem certCylH3_p0 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p1 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p2 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p3 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p4 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p5 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p6 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p7 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p8 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p9 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p10 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p11 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p12 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p13 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p14 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p15 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, true] certCylH3.mfactors) = true := by
  decide +kernel
