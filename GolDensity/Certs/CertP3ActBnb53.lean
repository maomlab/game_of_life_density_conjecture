import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3392–3455 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3392 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3393 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3394 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3395 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3396 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3397 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3398 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3399 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3400 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3401 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3402 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3403 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3404 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3405 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3406 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3407 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3408 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3409 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3410 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3411 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3412 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3413 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3414 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3415 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3416 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3417 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3418 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3419 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3420 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3421 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3422 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3423 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3424 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3425 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3426 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3427 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3428 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3429 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3430 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3431 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3432 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3433 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3434 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3435 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3436 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3437 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3438 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3439 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3440 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3441 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3442 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3443 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3444 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3445 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3446 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3447 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3448 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3449 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3450 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3451 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3452 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3453 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3454 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3455 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
