import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 576–639 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p576 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p577 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p578 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p579 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p580 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p581 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p582 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p583 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p584 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p585 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p586 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p587 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p588 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p589 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p590 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p591 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p592 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p593 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p594 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p595 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p596 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p597 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p598 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p599 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p600 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p601 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p602 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p603 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p604 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p605 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p606 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p607 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p608 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p609 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p610 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p611 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p612 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p613 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p614 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p615 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p616 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p617 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p618 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p619 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p620 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p621 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p622 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p623 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p624 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p625 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p626 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p627 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p628 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p629 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p630 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p631 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p632 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p633 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p634 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p635 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p636 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p637 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p638 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p639 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
