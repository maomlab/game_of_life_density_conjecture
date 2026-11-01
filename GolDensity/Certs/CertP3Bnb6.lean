import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 384–447 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p384 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p385 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p386 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p387 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p388 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p389 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p390 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p391 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p392 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p393 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p394 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p395 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p396 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p397 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p398 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p399 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p400 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p401 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p402 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p403 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p404 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p405 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p406 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p407 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p408 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p409 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p410 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p411 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p412 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p413 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p414 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p415 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p416 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p417 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p418 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p419 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p420 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p421 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p422 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p423 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p424 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p425 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p426 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p427 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p428 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p429 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p430 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p431 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p432 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p433 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p434 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p435 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p436 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p437 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p438 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p439 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p440 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p441 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p442 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p443 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p444 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p445 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p446 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p447 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
