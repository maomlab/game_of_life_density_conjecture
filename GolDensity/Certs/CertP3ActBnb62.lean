import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3968–4031 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3968 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3969 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3970 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3971 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3972 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3973 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3974 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3975 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3976 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3977 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3978 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3979 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3980 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3981 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3982 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3983 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3984 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3985 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3986 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3987 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3988 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3989 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3990 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3991 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3992 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3993 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3994 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3995 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3996 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3997 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3998 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3999 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4000 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4001 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4002 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4003 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4004 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4005 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4006 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4007 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4008 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4009 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4010 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4011 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4012 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4013 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4014 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4015 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4016 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4017 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4018 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4019 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4020 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4021 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4022 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4023 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4024 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4025 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4026 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4027 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4028 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4029 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4030 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p4031 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
