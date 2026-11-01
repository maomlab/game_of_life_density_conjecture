import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 576–639 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p576 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p577 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p578 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p579 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p580 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p581 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p582 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p583 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p584 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p585 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p586 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p587 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p588 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p589 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p590 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p591 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p592 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p593 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p594 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p595 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p596 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p597 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p598 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p599 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p600 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p601 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p602 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p603 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p604 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p605 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p606 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p607 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p608 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p609 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p610 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p611 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p612 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p613 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p614 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p615 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p616 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p617 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p618 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p619 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p620 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p621 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p622 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p623 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p624 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p625 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p626 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p627 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p628 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p629 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p630 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p631 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p632 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p633 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p634 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p635 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p636 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p637 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p638 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p639 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
