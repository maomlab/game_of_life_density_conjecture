import GolDensity.General
import GolDensity.Certs.CertVper4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–23 for `certVper4`. -/

set_option maxHeartbeats 0 in
theorem certVper4_p16 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, false, false, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p17 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, false, false, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p18 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, false, false, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p19 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, false, false, true, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p20 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, false, true, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p21 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, false, true, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p22 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, false, true, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p23 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [false, true, false, true, true, true] certVper4.mfactors) = true := by
  decide +kernel
