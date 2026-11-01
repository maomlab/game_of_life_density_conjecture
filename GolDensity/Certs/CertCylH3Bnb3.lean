import GolDensity.General
import GolDensity.Certs.CertCylH3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certCylH3`. -/

set_option maxHeartbeats 0 in
theorem certCylH3_p48 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p49 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p50 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p51 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p52 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p53 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p54 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p55 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p56 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p57 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p58 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p59 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p60 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p61 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, true] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p62 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, false] certCylH3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH3_p63 : bdfs certCylH3.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, true] certCylH3.mfactors) = true := by
  decide +kernel
