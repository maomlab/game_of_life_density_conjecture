import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 448–479 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p448 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p449 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p450 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p451 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p452 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p453 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p454 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p455 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p456 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p457 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p458 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p459 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p460 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p461 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p462 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p463 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p464 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p465 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p466 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p467 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p468 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p469 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p470 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p471 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p472 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p473 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p474 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p475 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p476 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p477 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p478 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p479 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
