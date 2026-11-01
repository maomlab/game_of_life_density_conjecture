import GolDensity.General
import GolDensity.Certs.CertCylH3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certCylH3`. -/

set_option maxHeartbeats 0 in
theorem certCylH3_p32 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p33 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p34 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p35 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p36 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p37 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p38 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p39 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p40 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p41 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p42 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p43 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p44 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p45 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p46 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p47 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, true] certCylH3.mfactors) = true := by
  decide +kernel
