import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1088–1151 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p1088 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1089 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1090 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1091 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1092 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1093 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1094 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1095 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1096 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1097 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1098 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1099 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1100 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1101 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1102 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1103 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1104 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1105 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1106 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1107 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1108 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1109 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1110 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1111 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1112 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1113 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1114 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1115 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1116 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1117 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1118 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1119 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1120 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1121 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1122 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1123 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1124 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1125 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1126 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1127 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1128 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1129 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1130 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1131 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1132 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1133 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1134 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1135 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1136 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1137 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1138 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1139 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1140 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1141 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1142 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1143 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1144 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1145 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1146 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1147 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1148 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1149 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1150 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1151 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
