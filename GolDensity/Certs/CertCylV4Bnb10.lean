import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 640–703 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p640 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p641 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p642 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p643 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p644 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p645 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p646 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p647 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p648 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p649 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p650 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p651 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p652 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p653 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p654 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p655 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p656 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p657 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p658 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p659 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p660 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p661 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p662 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p663 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p664 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p665 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p666 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p667 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p668 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p669 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p670 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p671 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p672 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p673 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p674 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p675 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p676 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p677 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p678 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p679 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p680 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p681 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p682 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p683 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p684 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p685 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p686 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p687 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p688 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p689 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p690 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p691 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p692 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p693 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p694 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p695 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p696 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p697 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p698 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p699 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p700 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p701 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p702 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p703 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
