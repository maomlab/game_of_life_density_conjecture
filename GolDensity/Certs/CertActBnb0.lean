import GolDensity.General
import GolDensity.Certs.CertActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certAct`. -/

set_option maxHeartbeats 0 in
theorem certAct_p0 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p1 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p2 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p3 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p4 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p5 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p6 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p7 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p8 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p9 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p10 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p11 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p12 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p13 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, true] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p14 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, false] certAct.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certAct_p15 : bdfs certAct.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, true] certAct.mfactors) = true := by
  decide +kernel
