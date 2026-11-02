import GolDensity.General
import GolDensity.Certs.CertTwP21x4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTwP21x4`. -/

set_option maxHeartbeats 0 in
theorem certTwP21x4_p32 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p33 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p34 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p35 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p36 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p37 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p38 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p39 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p40 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p41 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p42 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p43 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p44 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p45 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, true] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p46 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, false] certTwP21x4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP21x4_p47 : bdfs certTwP21x4.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, true] certTwP21x4.mfactors) = true := by
  decide +kernel
