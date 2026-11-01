import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3328–3391 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p3328 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3329 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3330 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3331 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3332 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3333 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3334 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3335 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3336 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3337 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3338 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3339 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3340 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3341 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3342 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3343 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3344 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3345 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3346 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3347 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3348 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3349 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3350 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3351 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3352 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3353 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3354 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3355 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3356 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3357 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3358 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3359 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3360 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3361 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3362 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3363 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3364 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3365 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3366 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3367 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3368 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3369 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3370 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3371 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3372 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3373 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3374 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3375 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3376 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3377 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3378 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3379 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3380 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3381 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3382 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3383 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3384 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3385 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3386 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3387 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3388 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3389 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3390 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3391 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
