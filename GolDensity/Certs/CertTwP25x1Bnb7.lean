import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 112–127 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p112 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p113 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p114 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p115 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p116 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p117 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p118 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p119 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p120 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p121 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p122 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p123 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p124 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p125 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p126 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p127 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, true, true, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
