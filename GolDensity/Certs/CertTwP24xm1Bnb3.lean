import GolDensity.General
import GolDensity.Certs.CertTwP24xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTwP24xm1`. -/

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p48 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p49 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p50 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p51 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p52 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p53 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p54 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p55 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p56 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p57 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p58 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p59 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p60 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p61 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p62 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p63 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel
