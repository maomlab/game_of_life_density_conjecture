import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1152–1215 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1152 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1153 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1154 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1155 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1156 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1157 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1158 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1159 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1160 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1161 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1162 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1163 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1164 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1165 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1166 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1167 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1168 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1169 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1170 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1171 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1172 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1173 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1174 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1175 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1176 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1177 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1178 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1179 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1180 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1181 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1182 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1183 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1184 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1185 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1186 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1187 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1188 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1189 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1190 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1191 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1192 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1193 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1194 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1195 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1196 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1197 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1198 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1199 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1200 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1201 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1202 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1203 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1204 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1205 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1206 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1207 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1208 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1209 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1210 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1211 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1212 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1213 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1214 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1215 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
