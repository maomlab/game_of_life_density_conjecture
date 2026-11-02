import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 160–175 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p160 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p161 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p162 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p163 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p164 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p165 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p166 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p167 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p168 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p169 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p170 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p171 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p172 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p173 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p174 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p175 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, false, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
