import GolDensity.SpaceTime
import GolDensity.Certs.CertST1xm1x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certST1xm1x2`. -/

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p16 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p17 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p18 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p19 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p20 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p21 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p22 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p23 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p24 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p25 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p26 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p27 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p28 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p29 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, true] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p30 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, false] certST1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST1xm1x2_p31 : bdfs certST1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, true] certST1xm1x2.mfactors) = true := by
  decide +kernel
