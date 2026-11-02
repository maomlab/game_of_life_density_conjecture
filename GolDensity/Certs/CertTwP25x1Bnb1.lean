import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p16 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p17 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p18 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p19 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p20 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p21 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p22 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p23 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p24 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p25 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p26 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p27 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p28 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p29 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p30 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p31 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, false, true, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
