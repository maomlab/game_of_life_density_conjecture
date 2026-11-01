import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 320–383 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p320 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p321 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p322 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p323 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p324 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p325 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p326 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p327 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p328 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p329 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p330 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p331 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p332 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p333 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p334 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p335 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p336 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p337 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p338 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p339 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p340 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p341 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p342 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p343 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p344 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p345 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p346 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p347 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p348 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p349 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p350 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p351 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p352 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p353 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p354 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p355 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p356 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p357 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p358 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p359 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p360 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p361 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p362 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p363 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p364 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p365 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p366 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p367 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p368 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p369 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p370 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p371 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p372 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p373 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p374 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p375 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p376 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p377 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p378 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p379 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p380 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p381 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p382 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p383 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
