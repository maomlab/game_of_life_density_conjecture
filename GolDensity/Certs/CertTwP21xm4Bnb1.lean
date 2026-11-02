import GolDensity.General
import GolDensity.Certs.CertTwP21xm4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certTwP21xm4`. -/

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p16 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, false, false, false, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p17 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, false, false, false, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p18 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, false, false, true, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p19 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, false, false, true, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p20 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, false, true, false, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p21 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, false, true, false, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p22 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, false, true, true, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p23 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, false, true, true, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p24 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, true, false, false, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p25 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, true, false, false, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p26 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, true, false, true, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p27 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, true, false, true, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p28 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, true, true, false, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p29 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, true, true, false, true] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p30 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, true, true, true, false] certTwP21xm4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21xm4_p31 : bdfs certTwP21xm4.base.c 16 6 (applyMPrefix 0 [false, true, true, true, true, true] certTwP21xm4.mfactors) = true := by
  decide +kernel
