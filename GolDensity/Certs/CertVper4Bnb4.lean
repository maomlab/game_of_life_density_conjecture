import GolDensity.General
import GolDensity.Certs.CertVper4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–39 for `certVper4`. -/

set_option maxHeartbeats 0 in
theorem certVper4_p32 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, false, false, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p33 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, false, false, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p34 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, false, false, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p35 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, false, false, true, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p36 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, false, true, false, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p37 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, false, true, false, true] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p38 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, false, true, true, false] certVper4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper4_p39 : bdfs certVper4.base.c 18 6 (applyMPrefix 0 [true, false, false, true, true, true] certVper4.mfactors) = true := by
  decide +kernel
