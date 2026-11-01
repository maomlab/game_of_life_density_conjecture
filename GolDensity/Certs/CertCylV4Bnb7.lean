import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 448–511 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p448 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p449 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p450 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p451 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p452 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p453 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p454 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p455 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p456 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p457 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p458 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p459 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p460 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p461 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p462 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p463 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p464 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p465 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p466 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p467 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p468 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p469 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p470 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p471 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p472 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p473 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p474 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p475 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p476 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p477 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p478 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p479 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p480 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p481 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p482 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p483 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p484 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p485 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p486 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p487 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p488 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p489 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p490 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p491 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p492 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p493 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p494 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p495 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p496 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p497 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p498 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p499 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p500 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p501 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p502 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p503 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p504 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p505 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p506 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p507 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p508 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p509 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p510 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p511 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
