import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 448–511 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p448 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p449 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p450 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p451 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p452 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p453 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p454 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p455 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p456 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p457 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p458 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p459 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p460 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p461 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p462 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p463 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p464 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p465 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p466 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p467 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p468 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p469 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p470 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p471 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p472 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p473 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p474 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p475 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p476 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p477 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p478 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p479 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p480 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p481 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p482 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p483 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p484 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p485 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p486 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p487 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p488 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p489 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p490 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p491 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p492 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p493 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p494 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p495 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p496 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p497 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p498 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p499 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p500 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p501 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p502 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p503 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p504 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p505 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p506 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p507 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p508 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p509 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p510 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p511 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
