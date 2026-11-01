import GolDensity.General
import GolDensity.Certs.CertActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certAct`. -/

set_option maxHeartbeats 0 in
theorem certAct_p16 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p17 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p18 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p19 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p20 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p21 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p22 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p23 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p24 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p25 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p26 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p27 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p28 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p29 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p30 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p31 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, true] certAct.mfactors) = true := by
  decide +kernel
