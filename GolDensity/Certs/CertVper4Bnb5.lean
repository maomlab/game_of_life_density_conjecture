import GolDensity.General
import GolDensity.Certs.CertVper4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 40–47 for `certVper4`. -/

set_option maxHeartbeats 0 in
theorem certVper4_p40 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, true, false, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p41 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, true, false, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p42 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, true, false, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p43 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, true, false, true, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p44 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, true, true, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p45 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, true, true, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p46 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, true, true, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p47 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, true, true, true, true] certVper4.mfactors) = true := by
  decide +kernel
