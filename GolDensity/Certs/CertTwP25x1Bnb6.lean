import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 96–111 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p96 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p97 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p98 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p99 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p100 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p101 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p102 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p103 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p104 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p105 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p106 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p107 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p108 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p109 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p110 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p111 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, false, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
