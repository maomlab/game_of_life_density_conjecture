import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 384–415 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p384 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p385 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p386 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p387 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p388 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p389 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p390 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p391 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p392 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p393 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p394 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p395 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p396 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p397 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p398 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p399 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p400 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p401 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p402 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p403 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p404 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p405 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p406 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p407 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p408 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p409 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p410 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p411 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p412 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p413 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p414 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p415 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
