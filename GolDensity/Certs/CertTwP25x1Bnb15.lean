import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 240–255 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p240 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p241 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p242 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p243 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p244 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p245 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p246 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p247 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p248 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p249 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p250 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p251 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p252 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p253 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p254 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p255 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, true, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
