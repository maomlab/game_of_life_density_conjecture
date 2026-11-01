import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 320–383 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p320 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p321 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p322 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p323 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p324 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p325 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p326 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p327 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p328 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p329 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p330 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p331 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p332 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p333 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p334 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p335 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p336 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p337 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p338 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p339 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p340 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p341 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p342 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p343 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p344 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p345 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p346 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p347 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p348 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p349 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p350 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p351 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p352 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p353 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p354 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p355 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p356 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p357 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p358 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p359 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p360 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p361 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p362 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p363 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p364 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p365 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p366 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p367 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p368 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p369 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p370 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p371 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p372 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p373 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p374 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p375 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p376 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p377 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p378 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p379 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p380 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p381 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p382 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p383 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
