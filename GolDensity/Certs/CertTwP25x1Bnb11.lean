import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 176–191 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p176 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p177 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p178 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p179 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p180 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p181 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p182 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p183 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p184 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p185 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p186 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p187 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p188 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p189 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p190 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p191 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, true, true, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
