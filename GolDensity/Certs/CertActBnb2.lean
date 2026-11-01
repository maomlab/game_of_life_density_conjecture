import GolDensity.General
import GolDensity.Certs.CertActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certAct`. -/

set_option maxHeartbeats 0 in
theorem certAct_p32 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p33 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p34 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p35 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p36 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p37 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p38 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p39 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p40 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p41 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p42 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p43 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p44 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p45 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p46 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p47 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, true] certAct.mfactors) = true := by
  decide +kernel
