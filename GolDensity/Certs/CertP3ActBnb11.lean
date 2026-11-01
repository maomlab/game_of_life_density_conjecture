import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 704–767 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p704 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p705 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p706 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p707 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p708 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p709 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p710 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p711 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p712 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p713 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p714 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p715 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p716 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p717 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p718 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p719 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p720 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p721 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p722 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p723 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p724 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p725 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p726 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p727 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p728 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p729 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p730 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p731 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p732 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p733 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p734 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p735 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p736 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p737 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p738 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p739 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p740 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p741 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p742 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p743 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p744 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p745 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p746 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p747 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p748 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p749 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p750 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p751 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p752 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p753 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p754 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p755 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p756 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p757 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p758 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p759 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p760 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p761 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p762 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p763 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p764 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p765 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p766 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p767 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
