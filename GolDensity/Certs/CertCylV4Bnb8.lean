import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 512–575 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p512 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p513 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p514 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p515 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p516 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p517 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p518 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p519 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p520 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p521 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p522 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p523 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p524 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p525 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p526 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p527 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p528 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p529 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p530 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p531 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p532 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p533 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p534 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p535 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p536 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p537 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p538 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p539 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p540 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p541 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p542 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p543 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p544 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p545 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p546 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p547 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p548 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p549 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p550 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p551 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p552 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p553 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p554 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p555 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p556 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p557 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p558 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p559 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p560 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p561 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p562 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p563 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p564 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p565 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p566 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p567 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p568 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p569 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p570 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p571 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p572 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p573 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p574 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p575 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
