import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1152–1215 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1152 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1153 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1154 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1155 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1156 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1157 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1158 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1159 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1160 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1161 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1162 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1163 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1164 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1165 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1166 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1167 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1168 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1169 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1170 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1171 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1172 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1173 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1174 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1175 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1176 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1177 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1178 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1179 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1180 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1181 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1182 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1183 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1184 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1185 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1186 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1187 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1188 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1189 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1190 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1191 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1192 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1193 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1194 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1195 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1196 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1197 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1198 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1199 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1200 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1201 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1202 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1203 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1204 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1205 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1206 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1207 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1208 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1209 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1210 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1211 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1212 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1213 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1214 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1215 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
