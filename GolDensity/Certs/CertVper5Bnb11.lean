import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 704–767 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p704 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p705 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p706 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p707 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p708 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p709 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p710 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p711 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p712 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p713 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p714 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p715 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p716 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p717 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p718 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p719 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p720 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p721 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p722 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p723 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p724 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p725 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p726 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p727 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p728 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p729 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p730 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p731 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p732 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p733 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p734 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p735 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p736 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p737 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p738 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p739 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p740 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p741 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p742 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p743 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p744 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p745 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p746 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p747 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p748 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p749 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p750 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p751 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p752 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p753 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p754 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p755 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p756 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p757 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p758 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p759 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p760 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p761 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p762 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p763 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p764 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p765 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p766 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p767 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
