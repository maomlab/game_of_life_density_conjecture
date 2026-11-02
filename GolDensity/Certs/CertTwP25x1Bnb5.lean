import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 80–95 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p80 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p81 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p82 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p83 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p84 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p85 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p86 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p87 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p88 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p89 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p90 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p91 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p92 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p93 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p94 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p95 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, true, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
