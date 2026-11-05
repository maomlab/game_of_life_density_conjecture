import GolDensity.General
import GolDensity.Certs.CertVper4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 56–63 for `certVper4`. -/

set_option maxHeartbeats 0 in
theorem certVper4_p56 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, true, false, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p57 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, true, false, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p58 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, true, false, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p59 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, true, false, true, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p60 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, true, true, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p61 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, true, true, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p62 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, true, true, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p63 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, true, true, true, true, true] certVper4.mfactors) = true := by
  decide +kernel
