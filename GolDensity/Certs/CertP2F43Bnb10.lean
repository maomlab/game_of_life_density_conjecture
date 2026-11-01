import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 320–351 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p320 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p321 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p322 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p323 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p324 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p325 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p326 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p327 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p328 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p329 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p330 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p331 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p332 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p333 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p334 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p335 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p336 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p337 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p338 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p339 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p340 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p341 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p342 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p343 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p344 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p345 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p346 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p347 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p348 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p349 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p350 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p351 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
