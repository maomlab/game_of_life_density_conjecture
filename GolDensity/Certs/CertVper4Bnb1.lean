import GolDensity.General
import GolDensity.Certs.CertVper4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 8–15 for `certVper4`. -/

set_option maxHeartbeats 0 in
theorem certVper4_p8 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, true, false, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p9 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, true, false, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p10 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, true, false, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p11 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, true, false, true, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p12 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, true, true, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p13 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, true, true, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p14 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, true, true, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p15 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, false, true, true, true, true] certVper4.mfactors) = true := by
  decide +kernel
