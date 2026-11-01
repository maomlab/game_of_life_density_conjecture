import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 640–703 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p640 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p641 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p642 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p643 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p644 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p645 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p646 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p647 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p648 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p649 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p650 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p651 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p652 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p653 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p654 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p655 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p656 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p657 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p658 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p659 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p660 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p661 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p662 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p663 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p664 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p665 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p666 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p667 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p668 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p669 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p670 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p671 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p672 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p673 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p674 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p675 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p676 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p677 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p678 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p679 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p680 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p681 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p682 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p683 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p684 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p685 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p686 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p687 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p688 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p689 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p690 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p691 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p692 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p693 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p694 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p695 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p696 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p697 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p698 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p699 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p700 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p701 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p702 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p703 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
