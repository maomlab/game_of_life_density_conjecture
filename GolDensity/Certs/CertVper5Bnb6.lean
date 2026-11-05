import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 384–447 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p384 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p385 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p386 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p387 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p388 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p389 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p390 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p391 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p392 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p393 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p394 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p395 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p396 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p397 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p398 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p399 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p400 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p401 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p402 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p403 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p404 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p405 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p406 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p407 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p408 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p409 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p410 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p411 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p412 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p413 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p414 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p415 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p416 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p417 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p418 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p419 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p420 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p421 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p422 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p423 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p424 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p425 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p426 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p427 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p428 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p429 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p430 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p431 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p432 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p433 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p434 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p435 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p436 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p437 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p438 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p439 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p440 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p441 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p442 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p443 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p444 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p445 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p446 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p447 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
