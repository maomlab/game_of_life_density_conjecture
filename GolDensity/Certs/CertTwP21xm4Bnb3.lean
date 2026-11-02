import GolDensity.General
import GolDensity.Certs.CertTwP21xm4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTwP21xm4`. -/

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p48 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p49 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p50 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p51 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p52 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p53 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p54 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p55 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p56 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p57 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p58 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p59 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p60 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p61 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p62 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p63 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, true] certTwP21xm4.mfactors) = true := by
  decide +kernel
