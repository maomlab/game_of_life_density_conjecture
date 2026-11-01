import GolDensity.General
import GolDensity.Certs.CertCylH4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certCylH4`. -/

set_option maxHeartbeats 0 in
theorem certCylH4_p48 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, false, false, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p49 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, false, false, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p50 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, false, false, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p51 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, false, false, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p52 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, false, true, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p53 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, false, true, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p54 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, false, true, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p55 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, false, true, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p56 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, true, false, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p57 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, true, false, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p58 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, true, false, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p59 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, true, false, true, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p60 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, true, true, false, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p61 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, true, true, false, true] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p62 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, true, true, true, false] certCylH4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH4_p63 : bdfs certCylH4.base.c 18 6 (applyMPrefix 0 [true, true, true, true, true, true] certCylH4.mfactors) = true := by
  decide +kernel
