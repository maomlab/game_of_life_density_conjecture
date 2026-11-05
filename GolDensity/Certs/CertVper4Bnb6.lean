import GolDensity.General
import GolDensity.Certs.CertVper4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–55 for `certVper4`. -/

set_option maxHeartbeats 0 in
theorem certVper4_p48 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, false, false, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p49 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, false, false, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p50 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, false, false, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p51 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, false, false, true, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p52 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, false, true, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p53 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, false, true, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p54 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, false, true, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p55 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, false, true, true, true] certVper4.mfactors) = true := by
  decide +kernel
