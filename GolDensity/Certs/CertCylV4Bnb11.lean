import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 704–767 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p704 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p705 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p706 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p707 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p708 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p709 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p710 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p711 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p712 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p713 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p714 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p715 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p716 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p717 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p718 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p719 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p720 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p721 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p722 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p723 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p724 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p725 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p726 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p727 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p728 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p729 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p730 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p731 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p732 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p733 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p734 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p735 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p736 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p737 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p738 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p739 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p740 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p741 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p742 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p743 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p744 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p745 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p746 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p747 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p748 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p749 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p750 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p751 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p752 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p753 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p754 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p755 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p756 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p757 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p758 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p759 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p760 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p761 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p762 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p763 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p764 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p765 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p766 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p767 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
