import GolDensity.SpaceTime
import GolDensity.Certs.CertSTm1xm1x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certSTm1xm1x2`. -/

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p16 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p17 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p18 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p19 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p20 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p21 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p22 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p23 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p24 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p25 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p26 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p27 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p28 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p29 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p30 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, false] certSTm1xm1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm1xm1x2_p31 : bdfs certSTm1xm1x2.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, true] certSTm1xm1x2.mfactors) = true := by
  decide +kernel
