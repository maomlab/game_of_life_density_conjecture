import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1024–1087 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1024 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1025 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1026 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1027 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1028 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1029 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1030 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1031 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1032 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1033 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1034 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1035 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1036 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1037 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1038 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1039 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1040 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1041 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1042 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1043 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1044 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1045 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1046 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1047 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1048 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1049 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1050 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1051 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1052 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1053 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1054 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1055 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1056 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1057 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1058 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1059 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1060 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1061 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1062 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1063 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1064 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1065 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1066 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1067 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1068 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1069 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1070 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1071 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1072 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1073 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1074 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1075 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1076 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1077 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1078 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1079 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1080 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1081 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1082 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1083 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1084 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1085 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1086 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1087 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
