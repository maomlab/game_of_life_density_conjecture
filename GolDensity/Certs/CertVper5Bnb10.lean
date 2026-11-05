import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 640–703 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p640 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p641 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p642 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p643 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p644 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p645 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p646 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p647 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p648 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p649 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p650 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p651 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p652 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p653 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p654 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p655 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p656 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p657 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p658 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p659 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p660 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p661 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p662 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p663 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p664 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p665 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p666 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p667 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p668 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p669 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p670 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p671 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p672 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p673 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p674 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p675 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p676 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p677 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p678 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p679 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p680 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p681 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p682 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p683 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p684 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p685 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p686 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p687 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p688 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p689 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p690 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p691 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p692 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p693 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p694 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p695 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p696 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p697 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p698 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p699 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p700 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p701 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p702 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p703 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
