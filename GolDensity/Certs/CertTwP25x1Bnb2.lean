import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p32 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p33 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p34 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p35 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p36 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p37 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p38 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p39 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p40 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p41 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p42 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p43 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p44 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p45 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p46 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p47 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, false, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
