import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 640–703 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p640 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p641 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p642 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p643 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p644 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p645 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p646 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p647 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p648 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p649 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p650 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p651 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p652 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p653 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p654 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p655 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p656 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p657 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p658 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p659 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p660 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p661 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p662 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p663 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p664 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p665 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p666 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p667 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p668 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p669 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p670 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p671 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p672 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p673 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p674 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p675 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p676 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p677 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p678 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p679 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p680 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p681 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p682 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p683 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p684 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p685 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p686 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p687 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p688 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p689 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p690 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p691 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p692 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p693 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p694 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p695 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p696 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p697 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p698 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p699 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p700 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p701 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p702 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p703 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
