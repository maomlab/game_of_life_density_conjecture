import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3712–3775 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3712 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3713 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3714 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3715 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3716 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3717 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3718 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3719 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3720 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3721 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3722 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3723 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3724 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3725 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3726 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3727 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3728 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3729 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3730 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3731 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3732 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3733 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3734 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3735 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3736 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3737 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3738 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3739 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3740 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3741 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3742 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3743 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3744 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3745 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3746 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3747 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3748 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3749 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3750 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3751 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3752 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3753 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3754 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3755 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3756 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3757 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3758 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3759 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3760 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3761 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3762 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3763 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3764 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3765 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3766 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3767 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3768 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3769 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3770 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3771 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3772 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3773 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3774 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3775 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
