import GolDensity.General
import GolDensity.Certs.CertTwP24xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certTwP24xm1`. -/

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p16 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, false, false, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p17 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, false, false, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p18 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, false, false, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p19 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, false, false, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p20 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, false, true, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p21 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, false, true, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p22 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, false, true, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p23 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, false, true, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p24 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, true, false, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p25 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, true, false, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p26 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, true, false, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p27 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, true, false, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p28 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, true, true, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p29 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, true, true, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p30 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, true, true, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p31 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [false, true, true, true, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel
