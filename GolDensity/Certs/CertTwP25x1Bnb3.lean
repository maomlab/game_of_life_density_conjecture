import GolDensity.General
import GolDensity.Certs.CertTwP25x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTwP25x1`. -/

set_option maxHeartbeats 0 in
theorem certTwP25x1_p48 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p49 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p50 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p51 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p52 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p53 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p54 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p55 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, false, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p56 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, false, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p57 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, false, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p58 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, false, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p59 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, false, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p60 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, true, false, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p61 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, true, false, true] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p62 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, true, true, false] certTwP25x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP25x1_p63 : bdfs certTwP25x1.base.c 18 8 (applyMPrefix 0 [false, false, true, true, true, true, true, true] certTwP25x1.mfactors) = true := by
  decide +kernel
