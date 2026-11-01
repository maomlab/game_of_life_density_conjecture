import GolDensity.General
import GolDensity.Certs.CertActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certAct`. -/

set_option maxHeartbeats 0 in
theorem certAct_p48 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p49 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p50 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p51 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p52 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p53 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p54 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p55 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p56 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p57 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p58 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p59 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p60 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p61 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p62 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p63 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, true] certAct.mfactors) = true := by
  decide +kernel
