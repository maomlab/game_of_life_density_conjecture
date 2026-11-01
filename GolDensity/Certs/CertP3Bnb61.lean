import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3904–3967 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p3904 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3905 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3906 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3907 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3908 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3909 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3910 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3911 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3912 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3913 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3914 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3915 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3916 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3917 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3918 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3919 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3920 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3921 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3922 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3923 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3924 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3925 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3926 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3927 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3928 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3929 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3930 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3931 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3932 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3933 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3934 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3935 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3936 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3937 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3938 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3939 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3940 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3941 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3942 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3943 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3944 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3945 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3946 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3947 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3948 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3949 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3950 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3951 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3952 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3953 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3954 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3955 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3956 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3957 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3958 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3959 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3960 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3961 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3962 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3963 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3964 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3965 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3966 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3967 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
