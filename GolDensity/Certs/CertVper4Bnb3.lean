import GolDensity.General
import GolDensity.Certs.CertVper4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 24–31 for `certVper4`. -/

set_option maxHeartbeats 0 in
theorem certVper4_p24 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, true, false, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p25 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, true, false, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p26 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, true, false, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p27 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, true, false, true, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p28 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, true, true, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p29 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, true, true, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p30 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, true, true, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p31 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, true, true, true, true] certVper4.mfactors) = true := by
  decide +kernel
