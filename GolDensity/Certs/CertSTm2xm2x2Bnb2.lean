import GolDensity.SpaceTimeR
import GolDensity.Certs.CertSTm2xm2x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certSTm2xm2x2`. -/

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p32 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p33 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p34 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p35 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p36 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p37 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p38 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p39 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p40 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p41 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p42 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p43 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p44 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p45 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p46 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, false] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certSTm2xm2x2_p47 : bdfs certSTm2xm2x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, true] certSTm2xm2x2.mfactorsR) = true := by
  decide +kernel
