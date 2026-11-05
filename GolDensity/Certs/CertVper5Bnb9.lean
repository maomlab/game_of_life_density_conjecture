import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 576–639 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p576 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p577 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p578 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p579 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p580 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p581 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p582 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p583 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p584 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p585 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p586 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p587 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p588 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p589 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p590 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p591 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p592 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p593 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p594 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p595 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p596 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p597 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p598 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p599 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p600 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p601 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p602 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p603 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p604 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p605 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p606 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p607 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p608 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p609 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p610 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p611 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p612 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p613 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p614 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p615 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p616 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p617 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p618 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p619 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p620 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p621 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p622 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p623 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p624 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p625 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p626 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p627 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p628 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p629 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p630 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p631 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p632 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p633 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p634 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p635 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p636 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p637 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p638 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p639 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
