import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 480–511 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p480 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p481 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p482 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p483 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p484 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p485 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p486 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p487 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p488 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p489 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p490 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p491 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p492 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p493 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p494 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p495 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p496 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p497 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p498 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p499 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p500 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p501 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p502 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p503 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p504 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p505 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p506 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p507 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p508 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p509 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p510 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p511 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
