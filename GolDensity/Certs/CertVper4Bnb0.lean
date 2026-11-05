import GolDensity.General
import GolDensity.Certs.CertVper4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–7 for `certVper4`. -/

set_option maxHeartbeats 0 in
theorem certVper4_p0 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, false, false, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p1 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, false, false, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p2 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, false, false, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p3 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, false, false, true, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p4 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, false, true, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p5 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, false, true, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p6 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, false, true, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p7 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, false, true, true, true] certVper4.mfactors) = true := by
  decide +kernel
