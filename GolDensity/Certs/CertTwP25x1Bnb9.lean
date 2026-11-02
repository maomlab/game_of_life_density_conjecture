import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 144–159 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p144 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p145 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p146 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p147 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p148 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p149 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p150 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p151 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p152 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p153 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p154 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p155 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p156 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p157 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p158 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p159 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [true, false, false, true, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
