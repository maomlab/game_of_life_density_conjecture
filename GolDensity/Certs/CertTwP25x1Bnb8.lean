import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–143 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p128 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p129 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p130 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p131 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p132 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p133 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p134 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p135 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p136 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p137 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p138 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p139 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p140 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p141 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p142 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p143 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, false, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
