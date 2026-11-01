import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 352–383 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p352 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p353 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p354 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p355 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p356 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p357 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p358 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p359 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p360 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p361 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p362 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p363 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p364 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p365 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p366 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p367 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p368 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p369 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p370 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p371 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p372 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p373 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p374 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p375 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p376 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p377 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p378 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p379 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p380 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p381 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p382 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p383 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
