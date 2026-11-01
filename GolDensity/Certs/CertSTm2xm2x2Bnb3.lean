import GolDensity.SpaceTimeR
import GolDensity.Certs.CertSTm2xm2x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certSTm2xm2x2`. -/

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p48 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p49 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p50 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p51 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p52 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p53 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p54 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p55 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p56 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p57 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p58 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p59 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p60 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p61 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p62 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p63 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel
