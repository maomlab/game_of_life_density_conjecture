import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 512–575 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p512 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p513 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p514 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p515 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p516 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p517 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p518 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p519 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p520 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p521 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p522 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p523 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p524 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p525 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p526 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p527 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p528 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p529 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p530 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p531 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p532 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p533 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p534 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p535 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p536 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p537 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p538 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p539 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p540 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p541 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p542 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p543 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p544 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p545 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p546 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p547 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p548 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p549 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p550 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p551 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p552 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p553 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p554 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p555 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p556 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p557 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p558 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p559 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p560 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p561 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p562 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p563 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p564 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p565 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p566 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p567 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p568 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p569 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p570 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p571 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p572 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p573 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p574 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p575 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
