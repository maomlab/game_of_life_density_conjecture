import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 448–511 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p448 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p449 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p450 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p451 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p452 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p453 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p454 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p455 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p456 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p457 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p458 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p459 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p460 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p461 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p462 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p463 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p464 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p465 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p466 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p467 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p468 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p469 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p470 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p471 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p472 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p473 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p474 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p475 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p476 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p477 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p478 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p479 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p480 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p481 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p482 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p483 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p484 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p485 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p486 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p487 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p488 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p489 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p490 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p491 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p492 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p493 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p494 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p495 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p496 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p497 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p498 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p499 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p500 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p501 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p502 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p503 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p504 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p505 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p506 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p507 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p508 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p509 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p510 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p511 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
