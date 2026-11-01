import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 704–767 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p704 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p705 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p706 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p707 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p708 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p709 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p710 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p711 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p712 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p713 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p714 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p715 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p716 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p717 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p718 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p719 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p720 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p721 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p722 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p723 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p724 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p725 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p726 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p727 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p728 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p729 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p730 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p731 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p732 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p733 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p734 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p735 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p736 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p737 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p738 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p739 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p740 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p741 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p742 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p743 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p744 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p745 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p746 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p747 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p748 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p749 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p750 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p751 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p752 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p753 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p754 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p755 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p756 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p757 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p758 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p759 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p760 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p761 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p762 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p763 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p764 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p765 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p766 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p767 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
