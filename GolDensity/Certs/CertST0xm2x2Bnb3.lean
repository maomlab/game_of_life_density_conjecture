import GolDensity.SpaceTimeR
import GolDensity.Certs.CertST0xm2x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certST0xm2x2`. -/

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p48 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, false] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p49 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, true] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p50 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, false] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p51 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, true] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p52 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, false] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p53 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, true] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p54 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, false] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p55 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, true] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p56 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, false] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p57 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, true] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p58 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, false] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p59 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, true] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p60 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, false] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p61 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, true] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p62 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, false] certST0xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm2x2_p63 : bdfs certST0xm2x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, true] certST0xm2x2.mfactorsR) = true := by
  decide +kernel
