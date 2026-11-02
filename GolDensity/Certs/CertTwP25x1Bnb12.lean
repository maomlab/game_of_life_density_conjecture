import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 192–207 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p192 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p193 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p194 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p195 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p196 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p197 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p198 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p199 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p200 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p201 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p202 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p203 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p204 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p205 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p206 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p207 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, true, false, false, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
