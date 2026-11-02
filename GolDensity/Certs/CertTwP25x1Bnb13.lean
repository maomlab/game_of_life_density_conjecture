import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 208–223 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p208 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p209 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p210 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p211 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p212 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p213 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p214 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p215 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p216 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p217 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p218 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p219 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p220 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p221 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p222 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p223 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, true, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
