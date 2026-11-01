import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3904–3967 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3904 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3905 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3906 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3907 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3908 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3909 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3910 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3911 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3912 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3913 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3914 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3915 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3916 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3917 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3918 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3919 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3920 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3921 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3922 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3923 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3924 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3925 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3926 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3927 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3928 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3929 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3930 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3931 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3932 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3933 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3934 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3935 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3936 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3937 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3938 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3939 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3940 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3941 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3942 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3943 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3944 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3945 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3946 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3947 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3948 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3949 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3950 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3951 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3952 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3953 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3954 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3955 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3956 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3957 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3958 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3959 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3960 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3961 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3962 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3963 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3964 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3965 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3966 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3967 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
