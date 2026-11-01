import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 576–639 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p576 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p577 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p578 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p579 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p580 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p581 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p582 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p583 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p584 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p585 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p586 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p587 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p588 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p589 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p590 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p591 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p592 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p593 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p594 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p595 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p596 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p597 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p598 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p599 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p600 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p601 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p602 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p603 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p604 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p605 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p606 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p607 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p608 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p609 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p610 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p611 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p612 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p613 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p614 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p615 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p616 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p617 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p618 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p619 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p620 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p621 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p622 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p623 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p624 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p625 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p626 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p627 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p628 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p629 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p630 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p631 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p632 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p633 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p634 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p635 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p636 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p637 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p638 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p639 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
