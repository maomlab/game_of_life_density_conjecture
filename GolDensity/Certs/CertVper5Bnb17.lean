import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1088–1151 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1088 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1089 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1090 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1091 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1092 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1093 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1094 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1095 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1096 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1097 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1098 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1099 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1100 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1101 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1102 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1103 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1104 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1105 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1106 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1107 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1108 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1109 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1110 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1111 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1112 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1113 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1114 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1115 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1116 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1117 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1118 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1119 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1120 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1121 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1122 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1123 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1124 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1125 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1126 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1127 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1128 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1129 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1130 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1131 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1132 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1133 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1134 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1135 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1136 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1137 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1138 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1139 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1140 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1141 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1142 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1143 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1144 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1145 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1146 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1147 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1148 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1149 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1150 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1151 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
