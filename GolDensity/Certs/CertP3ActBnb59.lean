import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3776–3839 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3776 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3777 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3778 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3779 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3780 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3781 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3782 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3783 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3784 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3785 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3786 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3787 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3788 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3789 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3790 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3791 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3792 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3793 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3794 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3795 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3796 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3797 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3798 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3799 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3800 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3801 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3802 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3803 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3804 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3805 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3806 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3807 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3808 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3809 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3810 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3811 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3812 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3813 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3814 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3815 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3816 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3817 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3818 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3819 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3820 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3821 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3822 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3823 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3824 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3825 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3826 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3827 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3828 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3829 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3830 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3831 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3832 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3833 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3834 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3835 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3836 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3837 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3838 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3839 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
