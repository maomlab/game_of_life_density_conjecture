import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–79 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p64 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p65 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p66 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p67 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p68 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p69 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p70 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p71 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p72 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p73 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p74 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p75 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p76 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p77 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p78 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p79 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, true, false, false, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
