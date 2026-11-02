import GolDensity.General
import GolDensity.Certs.CertTwP21x4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTwP21x4`. -/

set_option maxHeartbeats 0 in
theorem certTwP21x4_p48 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p49 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p50 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p51 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p52 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p53 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p54 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p55 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p56 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p57 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p58 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p59 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p60 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p61 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p62 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p63 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel
