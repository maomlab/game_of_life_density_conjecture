import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 384–447 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p384 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p385 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p386 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p387 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p388 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p389 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p390 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p391 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p392 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p393 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p394 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p395 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p396 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p397 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p398 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p399 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p400 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p401 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p402 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p403 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p404 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p405 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p406 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p407 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p408 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p409 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p410 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p411 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p412 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p413 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p414 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p415 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p416 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p417 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p418 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p419 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p420 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p421 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p422 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p423 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p424 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p425 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p426 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p427 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p428 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p429 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p430 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p431 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p432 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p433 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p434 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p435 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p436 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p437 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p438 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p439 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p440 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p441 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p442 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p443 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p444 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p445 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p446 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p447 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
