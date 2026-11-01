import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 384–447 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p384 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p385 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p386 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p387 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p388 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p389 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p390 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p391 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p392 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p393 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p394 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p395 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p396 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p397 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p398 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p399 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p400 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p401 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p402 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p403 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p404 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p405 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p406 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p407 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p408 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p409 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p410 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p411 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p412 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p413 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p414 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p415 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p416 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p417 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p418 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p419 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p420 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p421 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p422 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p423 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p424 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p425 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p426 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p427 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p428 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p429 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p430 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p431 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p432 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p433 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p434 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p435 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p436 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p437 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p438 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p439 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p440 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p441 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p442 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p443 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p444 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p445 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p446 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p447 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
