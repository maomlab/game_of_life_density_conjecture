import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3840–3903 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3840 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3841 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3842 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3843 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3844 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3845 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3846 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3847 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3848 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3849 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3850 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3851 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3852 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3853 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3854 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3855 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3856 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3857 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3858 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3859 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3860 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3861 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3862 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3863 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3864 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3865 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3866 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3867 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3868 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3869 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3870 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3871 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3872 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3873 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3874 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3875 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3876 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3877 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3878 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3879 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3880 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3881 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3882 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3883 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3884 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3885 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3886 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3887 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3888 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3889 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3890 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3891 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3892 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3893 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3894 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3895 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3896 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3897 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3898 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3899 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3900 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3901 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3902 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3903 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
