import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3520–3583 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3520 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3521 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3522 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3523 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3524 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3525 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3526 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3527 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3528 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3529 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3530 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3531 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3532 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3533 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3534 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3535 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3536 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3537 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3538 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3539 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3540 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3541 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3542 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3543 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3544 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3545 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3546 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3547 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3548 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3549 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3550 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3551 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3552 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3553 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3554 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3555 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3556 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3557 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3558 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3559 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3560 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3561 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3562 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3563 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3564 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3565 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3566 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3567 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3568 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3569 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3570 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3571 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3572 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3573 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3574 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3575 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3576 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3577 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3578 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3579 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3580 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3581 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3582 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3583 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
