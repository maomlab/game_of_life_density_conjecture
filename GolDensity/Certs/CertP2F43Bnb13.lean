import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 416–447 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p416 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p417 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p418 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p419 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p420 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p421 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p422 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p423 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p424 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p425 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p426 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p427 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p428 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p429 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p430 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p431 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p432 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p433 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p434 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p435 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p436 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p437 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p438 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p439 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p440 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p441 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p442 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p443 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p444 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p445 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p446 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p447 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
