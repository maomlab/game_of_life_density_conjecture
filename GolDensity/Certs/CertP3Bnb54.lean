import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3456–3519 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p3456 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3457 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3458 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3459 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3460 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3461 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3462 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3463 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3464 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3465 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3466 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3467 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3468 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3469 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3470 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3471 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3472 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3473 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3474 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3475 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3476 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3477 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3478 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3479 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3480 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3481 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3482 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3483 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3484 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3485 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3486 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3487 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3488 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3489 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3490 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3491 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3492 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3493 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3494 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3495 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3496 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3497 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3498 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3499 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3500 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3501 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3502 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3503 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3504 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3505 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3506 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3507 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3508 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3509 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3510 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3511 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3512 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3513 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3514 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3515 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3516 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3517 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3518 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3519 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
