import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 320–383 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p320 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p321 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p322 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p323 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p324 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p325 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p326 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p327 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p328 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p329 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p330 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p331 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p332 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p333 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p334 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p335 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p336 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p337 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p338 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p339 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p340 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p341 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p342 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p343 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p344 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p345 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p346 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p347 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p348 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p349 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p350 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p351 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p352 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p353 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p354 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p355 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p356 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p357 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p358 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p359 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p360 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p361 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p362 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p363 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p364 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p365 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p366 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p367 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p368 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p369 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p370 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p371 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p372 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p373 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p374 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p375 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p376 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p377 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p378 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p379 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p380 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p381 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p382 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p383 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
