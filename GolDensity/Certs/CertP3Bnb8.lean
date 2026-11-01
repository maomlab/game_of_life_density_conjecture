import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 512–575 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p512 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p513 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p514 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p515 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p516 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p517 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p518 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p519 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p520 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p521 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p522 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p523 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p524 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p525 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p526 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p527 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p528 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p529 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p530 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p531 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p532 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p533 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p534 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p535 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p536 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p537 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p538 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p539 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p540 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p541 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p542 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p543 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p544 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p545 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p546 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p547 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p548 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p549 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p550 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p551 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p552 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p553 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p554 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p555 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p556 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p557 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p558 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p559 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p560 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p561 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p562 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p563 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p564 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p565 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p566 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p567 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p568 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p569 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p570 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p571 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p572 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p573 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p574 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p575 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
