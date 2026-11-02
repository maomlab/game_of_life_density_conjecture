import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 224–239 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p224 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p225 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p226 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p227 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p228 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p229 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p230 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p231 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p232 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p233 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p234 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p235 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p236 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p237 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p238 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p239 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, true, false, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
