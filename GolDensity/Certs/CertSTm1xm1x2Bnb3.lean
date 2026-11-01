import GolDensity.SpaceTime
import GolDensity.Certs.CertSTm1xm1x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certSTm1xm1x2`. -/

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p48 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p49 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p50 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p51 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p52 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p53 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p54 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p55 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p56 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p57 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p58 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p59 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p60 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p61 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p62 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p63 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel
