import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1024–1087 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1024 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1025 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1026 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1027 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1028 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1029 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1030 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1031 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1032 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1033 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1034 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1035 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1036 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1037 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1038 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1039 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1040 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1041 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1042 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1043 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1044 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1045 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1046 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1047 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1048 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1049 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1050 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1051 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1052 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1053 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1054 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1055 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1056 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1057 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1058 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1059 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1060 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1061 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1062 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1063 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1064 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1065 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1066 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1067 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1068 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1069 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1070 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1071 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1072 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1073 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1074 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1075 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1076 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1077 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1078 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1079 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1080 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1081 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1082 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1083 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1084 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1085 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1086 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1087 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
