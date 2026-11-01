import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 320–383 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p320 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p321 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p322 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p323 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p324 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p325 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p326 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p327 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p328 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p329 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p330 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p331 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p332 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p333 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p334 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p335 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p336 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p337 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p338 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p339 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p340 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p341 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p342 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p343 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p344 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p345 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p346 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p347 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p348 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p349 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p350 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p351 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p352 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p353 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p354 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p355 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p356 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p357 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p358 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p359 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p360 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p361 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p362 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p363 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p364 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p365 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p366 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p367 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p368 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p369 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p370 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p371 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p372 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p373 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p374 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p375 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p376 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p377 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p378 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p379 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p380 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p381 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p382 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p383 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
