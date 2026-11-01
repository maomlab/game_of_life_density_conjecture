import GolDensity.General
import GolDensity.Certs.CertCylH4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certCylH4`. -/

set_option maxHeartbeats 0 in
theorem certCylH4_p32 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, false, false, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p33 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, false, false, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p34 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, false, false, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p35 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, false, false, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p36 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, false, true, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p37 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, false, true, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p38 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, false, true, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p39 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, false, true, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p40 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, true, false, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p41 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, true, false, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p42 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, true, false, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p43 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, true, false, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p44 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, true, true, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p45 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, true, true, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p46 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, true, true, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p47 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, false, true, true, true, true] certCylH4.mfactors) = true := by
  decide +kernel
