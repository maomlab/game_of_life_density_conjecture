import GolDensity.SpaceTimeR
import GolDensity.Certs.CertST2xm2x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certST2xm2x2`. -/

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p16 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, false] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p17 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, true] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p18 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, false] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p19 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, true] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p20 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, false] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p21 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, true] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p22 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, false] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p23 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, true] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p24 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, false] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p25 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, true] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p26 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, false] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p27 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, true] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p28 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, false] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p29 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, true] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p30 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, false] certST2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2xm2x2_p31 : bdfs certST2xm2x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, true] certST2xm2x2.mfactorsR) = true := by
  decide +kernel
