import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 4032–4095 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p4032 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4033 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4034 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4035 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4036 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4037 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4038 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4039 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4040 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4041 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4042 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4043 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4044 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4045 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4046 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4047 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4048 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4049 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4050 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4051 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4052 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4053 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4054 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4055 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4056 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4057 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4058 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4059 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4060 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4061 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4062 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4063 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4064 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4065 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4066 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4067 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4068 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4069 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4070 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4071 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4072 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4073 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4074 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4075 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4076 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4077 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4078 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4079 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4080 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4081 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4082 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4083 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4084 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4085 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4086 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4087 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4088 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4089 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4090 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4091 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4092 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4093 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4094 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p4095 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
