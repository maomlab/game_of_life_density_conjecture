import GolDensity.General
import GolDensity.Certs.CertTwP24xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTwP24xm1`. -/

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p32 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p33 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p34 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p35 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p36 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p37 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p38 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p39 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p40 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p41 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p42 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p43 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p44 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p45 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, true] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p46 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, false] certTwP24xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTwP24xm1_p47 : bdfs certTwP24xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, true] certTwP24xm1.mfactors) = true := by
  decide +kernel
