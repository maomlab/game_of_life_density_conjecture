import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 512–575 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p512 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p513 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p514 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p515 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p516 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p517 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p518 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p519 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p520 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p521 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p522 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p523 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p524 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p525 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p526 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p527 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p528 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p529 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p530 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p531 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p532 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p533 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p534 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p535 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p536 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p537 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p538 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p539 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p540 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p541 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p542 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p543 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p544 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p545 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p546 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p547 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p548 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p549 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p550 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p551 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p552 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p553 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p554 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p555 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p556 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p557 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p558 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p559 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p560 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p561 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p562 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p563 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p564 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p565 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p566 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p567 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p568 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p569 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p570 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p571 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p572 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p573 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p574 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p575 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
